import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32009 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 123158389456992) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1062952873400696883) (lf 125908377247941) (lf 125908377247941)) (node (lf 136354878750888) (lf 8781541973183208931348) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1171595) (lf 783709907374686232) (lf 1171595) (lf 1171595)) (node (lf 12416524453) (lf 7379535384781250838556) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 7231817306008113594376) (lf 14027432077) (lf 14027432077)) (node (lf 2007219) (lf 10738466848) (lf 2007219) (lf 2007219))) (node (node (lf 1677910035) (lf 1144001176099864606) (lf 1677910035) (lf 1677910035)) (node (lf 9002839869819446395028) (lf 900825486107148352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 7305577262904345001996) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025498824900668) (lf 130855172161606) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 33537319477261) (lf 1008908580441292858) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 9395658764) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8781713105571002810380) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 126456924340326) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 16577511494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 90170288537626) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171593) (lf 107212585173016) (lf 1171593) (lf 1171593)) (node (lf 4093943821) (lf 8265105201110486532124) (lf 4093943821) (lf 4093943821)) (node (lf 14966989007) (lf 7305649318299359805448) (lf 14966989007) (lf 14966989007)) (node (lf 8389566549) (lf 8781532974780047196196) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619751945) (lf 92368305782824) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466519) (lf 9371909869724328706120) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 7231844329804901122060) (lf 15101239449) (lf 15101239449)) (node (lf 1148555360443547838) (lf 130856782774366) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730676) (lf 12013649934) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15504007331) (lf 6936714440123032567822) (lf 15504007331) (lf 15504007331)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682362613922) (lf 1144052856904466556) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646791) (lf 16577822828) (lf 1646791) (lf 1646791)) (node (lf 62129856897071) (lf 10335813658) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 864776899690758172) (lf 5570256915) (lf 5570256915)) (node (lf 131404458745999) (lf 9371846796239801221150) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 8707745983091911983112) (lf 14027432137) (lf 14027432137)) (node (lf 1040503) (lf 107764756545596) (lf 1040503) (lf 1040503))) (node (node (lf 10268876937) (lf 1026916381881040942) (lf 10268876937) (lf 10268876937)) (node (lf 8120639513) (lf 1144037459111051360) (lf 8120639513) (lf 8120639513)) (node (lf 8255168603) (lf 738667313292935180) (lf 8255168603) (lf 8255168603)) (lf 70926889525345)) (node (node (lf 105014032031887) (lf 954873085252239432) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 10335182874) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 8707754993589701623822) (lf 15906676933) (lf 15906676933)) (lf 3440943))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 756690506821730332) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 76974940848136) (lf 1679555) (lf 1679555)) (node (lf 1144045712428351662) (lf 8191237162221244547104) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10182836931263069331474) (lf 1134992877333479452) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1482805) (lf 9150593962542034059310) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 9127854088) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8389615675) (lf 114362363281476) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 1008905281906409524) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528627387) (lf 936847137911209992) (lf 138001528627387) (lf 138001528627387)) (node (lf 52232909938719) (lf 8191246158425383026700) (lf 52232909938719) (lf 52232909938719)) (lf 3383707)) (node (node (lf 53328528793625) (lf 1117009265149542484) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559225) (lf 882803944261713956) (lf 12953559225) (lf 12953559225)) (node (lf 15504007367) (lf 6051252713483388846100) (lf 15504007367) (lf 15504007367)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 1135030264486920288) (lf 12953329821) (lf 12953329821)) (node (lf 8412670170696942895236) (lf 936856486645727300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354744303784) (lf 122055723565076) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 918820095354028164) (lf 878307490654584856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416524425) (lf 837755300114546716) (lf 12416524425) (lf 12416524425)) (node (lf 1062963875027648652) (lf 8707556831907562078216) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056419) (lf 8781713116566119088160) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 974905) (lf 9150593972437638709312) (lf 974905) (lf 974905)) (node (lf 9076798001593970114710) (lf 8707529812508821061644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 1062958372301406278) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914654638235) (lf 107214866874426) (lf 103914654638235) (lf 103914654638235)) (node (lf 8389107741) (lf 999876089398845452) (lf 8389107741) (lf 8389107741)) (node (lf 53332689952801) (lf 81373390077966) (lf 53332689952801) (lf 53332689952801)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 13960110160) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194661) (lf 8191237158922709663770) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026907785) (lf 1143997877564981272) (lf 14026907785) (lf 14026907785)) (node (lf 1433647) (lf 1008892085954936860) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 8707601867903835865096) (lf 13893165199) (lf 13893165199)) (node (lf 7852433461) (lf 8191291207615796346916) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330320810210796666888) (lf 1134999474403246120) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1368215) (lf 9371981927318366765128) (lf 1368215) (lf 1368215)) (node (lf 16711950537) (lf 8191075021639542636556) (lf 16711950537) (lf 16711950537)) (node (lf 70927023841393) (lf 15972958318) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 52229017165847) (lf 1026927930309902400) (lf 52229017165847) (lf 52229017165847)) (node (lf 1135012671898681500) (lf 98415821193230) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 64328745918533) (lf 7231970431693979353102) (lf 64328745918533) (lf 64328745918533)) (lf 3211553))) (node (node (node (lf 4764803079) (lf 3260783) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613892) (lf 1008889886931681304) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399365) (lf 1048627) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332567834702) (lf 7674584212968361459744) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 14161191059) (lf 14161191059)) (node (lf 1581231) (lf 7896044225443127574568) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 8191246156226359771144) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 114361826410556) (lf 2089207) (lf 2089207))) (node (node (lf 12416393353) (lf 1116988374428614702) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 1135043453861691504) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 8707709956493916209164) (lf 14967070931) (lf 14967070931)) (lf 70926621089857)) (node (node (lf 122608365592719) (lf 109960491827272) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 738678303241830432) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845)) (lf 3522869))) (node (node (node (lf 1188989885655097350) (lf 3506553) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1333096278779019300) (lf 7822203199355556839452) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695939) (lf 5460875831733246869512) (lf 1695939) (lf 1695939)) (node (lf 70926084186193) (lf 7674737335355692335136) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339658901) (lf 756691608145297438) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 837768494254080052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 5903597691702104670220) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 129755526299716) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539944263818) (lf 1035926879670681652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150620029082) (lf 16577003528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 114358605185036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 1144030862913814612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 565315) (lf 936847139790258212) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 87970862596116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 125357412712548) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768226848834) (lf 999906881429028932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 893035) (lf 8707863083279293595668) (lf 893035) (lf 893035))) (node (node (lf 1216014783430647814) (lf 954870333587488792) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 876603) (lf 7379562406379015110684) (lf 876603) (lf 876603)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7305757420083579682852) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 900812293779554344) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 1116998268758130752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 6051225687487578062860) (lf 15101255881) (lf 15101255881)) (node (lf 2089087) (lf 130855843250256) (lf 2089087) (lf 2089087))) (node (node (lf 103914654638229) (lf 1135014320964337722) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665309) (lf 1071933684510515212) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321377) (lf 84671925010446) (lf 15101321377) (lf 15101321377)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 3557105701) (lf 138551552344176) (lf 3557105701) (lf 3557105701)) (node (lf 1477224663142137864) (lf 1112518864292118608) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 138554371817700) (lf 8191246166121964421146) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1319049) (lf 756690508633669660) (lf 1319049) (lf 1319049)) (node (lf 61026049777679) (lf 9298185919634883772444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 7305757404690416893960) (lf 1712209) (lf 1712209)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345582600) (lf 810743599766863918) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639465) (lf 1008922872280514644) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 6936714439023520940044) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023808609)) (node (node (lf 52228882882575) (lf 107215269527616) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 12013699092) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426148) (lf 8781496933888400261134) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 6912598055) (lf 7895918118056491204636) (lf 6912598055) (lf 6912598055)) (node (lf 1712329) (lf 135805658988654) (lf 1712329) (lf 1712329)) (node (lf 110621361574202983892762670) (lf 8781388857392947822624) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1026906486276390940) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 864783494948585512) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 114358336749576) (lf 6107619411) (lf 6107619411)) (node (lf 1693423836756623476) (lf 12617515068) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 32437673631771) (lf 1144009972192886830) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 98417297514532) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 7674728317161321299980) (lf 16846119067) (lf 16846119067)) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 1135017066589290568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 846764694902824992) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 8781713106670514438158) (lf 134705543946405) (lf 134705543946405)) (lf 3473719))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 9150368772665060474908) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 78074452492296) (lf 1794243) (lf 1794243)) (node (lf 974947) (lf 114359947362336) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 963857191004717086) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 9150611980239078457396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 7674485122781442850828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816699) (lf 999906878006476868) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143888236565) (lf 1116999922052169780) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575931) (lf 98415418540040) (lf 4362575931) (lf 4362575931)) (node (lf 140202833862815) (lf 936825696897597452) (lf 140202833862815) (lf 140202833862815)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 117657073221718) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 16577232932) (lf 1728707) (lf 1728707)) (node (lf 16711999689) (lf 90169885884436) (lf 16711999689) (lf 16711999689)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 1112503470458011718) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 6051252716781923729434) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 1008913529116033048) (lf 11745353871) (lf 11745353871)) (node (lf 892965) (lf 9298059818845317169180) (lf 892965) (lf 892965)) (node (lf 7449862223) (lf 8707583853505326350344) (lf 7449862223) (lf 7449862223)) (node (lf 8389599349) (lf 7305793448880598712356) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 963862688562855976) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9372062987713613070400) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 8191048000041778364428) (lf 14430052505) (lf 14430052505)) (node (lf 140204578824383) (lf 999913475076243536) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 846764701413228692) (lf 900827140743299136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472885) (lf 806234502782550030) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 7674566188674247294990) (lf 1859683) (lf 1859683)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 1135043458626453624) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 16577708126) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371768524) (lf 8707800036183045177370) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 936836692953890952) (lf 810733704162213916) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12819226767) (lf 1144000075715706908) (lf 12819226767) (lf 12819226767)) (node (lf 1513271052884099144) (lf 7305793433487435923464) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16443547861) (lf 8781650068370359042084) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780631) (lf 954858787842981934) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 9371972933313251541088) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 90169349013516) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023611969)) (node (node (lf 122606352326807) (lf 1135014321366990912) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 1062930883906732052) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 882783600880680974) (lf 130307497681093) (lf 130307497681093)) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 11745419399) (lf 9371657643955939688476) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 6051162634893771505672) (lf 745539) (lf 745539)) (node (lf 1144045712696983758) (lf 8707709967489032486944) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 29139004497941) (lf 85771236016156) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 1116985074618597416) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 936823497874341896) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 8191246189211708604484) (lf 2040053) (lf 2040053))) (node (node (lf 10404224882845128286226) (lf 900827139937992756) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 806234502379896840) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 8781532961585907662860) (lf 53332690034719) (lf 53332690034719)) (lf 3416479)) (node (node (lf 18144022470681) (lf 963886877818667092) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208975238779568160) (lf 12013797408) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13208400242012121219110) (lf 7231817312605183361044) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391803))) (node (node (node (lf 11342651529) (lf 3441023) (lf 11342651529) (lf 11342651529)) (node (lf 12416524453) (lf 7084360458003596869660) (lf 12416524453) (lf 12416524453)) (node (lf 1925259) (lf 6051198663690790535176) (lf 1925259) (lf 1925259)) (node (lf 2023669) (lf 936836692013875232) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 86870747643934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 1008908578629353530) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 639588121490604044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 8707800060372300988486) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 864793392365174842) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 846753703746043916) (lf 4094124061) (lf 4094124061)) (node (lf 9371954918371161194702) (lf 9396289548) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211535)) (node (node (lf 10805829785) (lf 1144031962425442390) (lf 10805829785) (lf 10805829785)) (node (lf 11953940565910847266882) (lf 1071955128611618852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16711983273) (lf 107762072190996) (lf 16711983273) (lf 16711983273)) (lf 3375433))))) (node (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 10805813401) (lf 1117015862219309152) (lf 10805813401) (lf 10805813401)) (node (lf 8412670172896167502018) (lf 1062952874139287612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 126459139653800) (lf 114359142055956) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1269899) (lf 810731505138958360) (lf 1269899) (lf 1269899)) (node (lf 11342749833) (lf 7822257242551085383708) (lf 11342749833) (lf 11342749833)) (node (lf 15906480325) (lf 7674539163777948139528) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 8707863089876363362336) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 9371846814931498893376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038151) (lf 7674512144379207122956) (lf 14967038151) (lf 14967038151)) (node (lf 139105067180221) (lf 13288603718) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 1008913531397734458) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 12013633548) (lf 4094074909) (lf 4094074909)) (node (lf 9371950412022486253726) (lf 1062926486464200716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3358995))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 1071965574978715718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764565946594) (lf 8191093043734633545754) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1319055) (lf 1116976279800709144) (lf 1319055) (lf 1319055)) (node (lf 7315365925) (lf 963856089681149980) (lf 7315365925) (lf 7315365925)) (node (lf 16040730831) (lf 7674584199774221926408) (lf 16040730831) (lf 16040730831)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188949) (lf 107213658914856) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564839) (lf 1008916275210747976) (lf 1564839) (lf 1564839)) (node (lf 16711852233) (lf 7305631306099873546252) (lf 16711852233) (lf 16711852233)) (node (lf 1148553160883421374) (lf 14899216478) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18144022454287) (lf 1008911878976176192) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697948) (lf 9530433550) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 7231862345302922264590) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (node (lf 1026913085091496068) (lf 8412417942723020161048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512009) (lf 15972810803) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 1062934183045595162) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 878307490923020316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176664227982) (lf 1008893185466564638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206733) (lf 882780302345797640) (lf 15101206733) (lf 15101206733)) (node (lf 974951) (lf 8707746011679214305340) (lf 974951) (lf 974951))) (node (node (lf 12416393365) (lf 1026927929101942830) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 9298276029010826690656) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 7231970430594467725324) (lf 6376087579) (lf 6376087579)) (lf 70926889525313)) (node (node (lf 122606218076303) (lf 1008916277022687304) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 12013748250) (lf 12819325103) (lf 12819325103)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794253) (lf 8190984947447971807240) (lf 1794253) (lf 1794253)) (node (lf 70926084202605) (lf 8707745996286051516448) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981046451145187346) (lf 1135014318951071772) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33538661720085) (lf 9371954891426951331886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287650685304852) (lf 8707863076682223829000) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8255266875) (lf 8707800059272789360708) (lf 8255266875) (lf 8255266875))) (node (node (lf 120407194820755) (lf 1008913530995081268) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001394393243) (lf 9127223304) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451359) (lf 8707754992490189996044) (lf 69825364451359) (lf 69825364451359)) (lf 3178761)) (node (node (lf 35736342732825) (lf 1117009268907638868) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559201) (lf 1112496871106445348) (lf 12953559201) (lf 12953559201)) (node (lf 16040911047) (lf 6936696429023057936404) (lf 16040911047) (lf 16040911047)) (lf 3408193)))) (node (node (node (node (lf 1161964990027153414) (lf 3244369) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 15100813469) (lf 1144037459983581280) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 1112503470323793988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 129752305074196) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 900803497686532120) (lf 1171471) (lf 1171471)) (node (lf 385059) (lf 9150422815860589019164) (lf 385059) (lf 385059)) (node (lf 1695823) (lf 6051252706886319079432) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1062937481580478496) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 837761898996252712) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 9298167925027583557696) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 8781316788803793485836) (lf 15101255893) (lf 15101255893)) (node (lf 139105000128700) (lf 1071965571556163654) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 86322065875085) (lf 1116994971498381370) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187765) (lf 999897532962947084) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 8707529813608332689422) (lf 70925010329633) (lf 70925010329633)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766563) (lf 136348770959472) (lf 2751766563) (lf 2751766563)) (node (lf 44535120453641) (lf 16577593424) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389533805) (lf 8707745992987516633114) (lf 8389533805) (lf 8389533805))) (node (node (lf 1319053) (lf 1144021517937393688) (lf 1319053) (lf 1319053)) (node (lf 3154436111) (lf 9150593952646429409308) (lf 3154436111) (lf 3154436111)) (node (lf 16040845519) (lf 8781388844198808289288) (lf 16040845519) (lf 16040845519)) (node (lf 16980582645) (lf 8707800041680603316260) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 1135014319756378152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023575) (lf 1117002666804641864) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 8707583855704349605900) (lf 15101141145) (lf 15101141145)) (node (lf 70927023841377) (lf 8781713150650979549278) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 34636831121423) (lf 1035933476740448320) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564735) (lf 806234503185203220) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 7305757407988951777294) (lf 59930162274341) (lf 59930162274341)) (lf 3244321))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 1466496) (lf 1646789) (lf 1646789)) (node (lf 110620845065368920025317422) (lf 90170691190816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 963856091493089308) (lf 10403111059) (lf 10403111059)) (node (lf 1581225) (lf 8264979106917989695528) (lf 1581225) (lf 1581225)) (node (lf 5839167571) (lf 8707754990291166740488) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 122058407919676) (lf 2023655) (lf 2023655))) (node (node (lf 6789122479188201341064) (lf 1116999921649516590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526441) (lf 1144050653250650224) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 8781496932788888633356) (lf 16846151899) (lf 16846151899)) (lf 70926620958785)) (node (node (lf 7010483411371519295630) (lf 109964249923656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 806234503990509600) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 9530507278) (lf 134706081079493) (lf 134706081079493)) (lf 3359031))) (node (node (node (lf 1188989886728839174) (lf 3187075) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1333088032240467976) (lf 7895990175650529263644) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1794255) (lf 5903597689503081414664) (lf 1794255) (lf 1794255)) (node (lf 1657395039200723052) (lf 108862389141536) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190661) (lf 810734803673841694) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568007182266614972436) (lf 8412580087702768582708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416773) (lf 6051171644292049518604) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 130855037943876) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 98965375549492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 999897532694511624) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664121374) (lf 8191291194421656813580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 1144030866671910996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 581699) (lf 11006271524) (lf 581699) (lf 581699)) (node (lf 16711999717) (lf 6936714443421567451156) (lf 16711999717) (lf 16711999717)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 1117018061242564708) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 1112511166905303108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909419) (lf 8781713109969049321492) (lf 909419) (lf 909419))) (node (node (lf 1216014783430770703) (lf 963853892469833752) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1342130966965370914) (lf 864776897878818844) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436465167) (lf 7674566185375712411656) (lf 5436465167) (lf 5436465167)) (node (lf 1728691) (lf 103365099356196) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 900827139132686376) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 1135012667536048192) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 7231817308207136849932) (lf 16711950551) (lf 16711950551)) (node (lf 70927023726687) (lf 13959692368) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914654638221) (lf 1144016569262653498) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 1071955127001006092) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025113761) (lf 6051252710184853962766) (lf 123710025113761) (lf 123710025113761)) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 6778331173) (lf 139647305891952) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614661) (lf 1112519963803762768) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233612) (lf 8781541976481743814682) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14027071625) (lf 878294296783290396) (lf 14027071625) (lf 14027071625)) (node (lf 61027123585039) (lf 1035913683719208988) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192777) (lf 7674692286165279014920) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929301) (lf 864786795295408174) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 1135023662652325972) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 7231862344203410636812) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023808577)) (node (node (lf 52231030431759) (lf 1116998270033264704) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523358271) (lf 9933086740) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 107761669537806) (lf 15906676963) (lf 15906676963)) (lf 3408169))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 14027399305) (lf 5460866824533992112136) (lf 14027399305) (lf 14027399305)) (node (lf 140203773485231) (lf 738678308409212960) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496403) (lf 1026927927893983260) (lf 15944596496403) (lf 15944596496403)) (node (lf 483379) (lf 9371846801737359360040) (lf 483379) (lf 483379)) (node (lf 5839151123) (lf 8191291192222633558024) (lf 5839151123) (lf 5839151123)) (node (lf 13872528070710259515448) (lf 1062952874743267388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50029859676187) (lf 864790093830291508) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 2023475) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967331868826) (lf 107761535320076) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 1135017070347386952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862583841) (lf 846764698862321696) (lf 70922862583841) (lf 70922862583841)) (node (lf 9003074083391570215076) (lf 1062927585975828494) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506487))) (node (node (node (lf 10268778629) (lf 3441021) (lf 10268778629) (lf 10268778629)) (node (lf 11342766245) (lf 9297942725255005323292) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 8190993954647226564616) (lf 1925315) (lf 1925315)) (node (lf 1007699) (lf 8191291205416773091360) (lf 1007699) (lf 1007699))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8781713136357328388164) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888236557) (lf 1135014320561684532) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 135798813884424) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 122055186694156) (lf 140202699612319) (lf 140202699612319)) (lf 3293453)) (node (node (lf 10805829789) (lf 117660831318102) (lf 10805829789) (lf 10805829789)) (node (lf 1859779) (lf 1062939679261089828) (lf 1859779) (lf 1859779)) (node (lf 16711999657) (lf 8191093040436098662420) (lf 16711999657) (lf 16711999657)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 1144039659006836836) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 13288128563) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 7231844337501482516506) (lf 15906726115) (lf 15906726115))) (node (node (lf 13892837519) (lf 1026904287253135384) (lf 13892837519) (lf 13892837519)) (node (lf 499725) (lf 9371846795140289593372) (lf 499725) (lf 499725)) (node (lf 6375989263) (lf 720650715760164872) (lf 6375989263) (lf 6375989263)) (node (lf 8121131093) (lf 7674728330355460833316) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 1008898684836642856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 9372081002112122585152) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 8781343810401557757964) (lf 16711868569) (lf 16711868569)) (node (lf 140203773386943) (lf 8781713142954398154832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 846764701413228684) (lf 954868683447631936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472861) (lf 846775145766289422) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 87970459942926) (lf 6913040483) (lf 6913040483)) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 1144050654123114616) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 15838576691) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 122056126218266) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 878300893853155356) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 9298275991627431346204) (lf 16040583343) (lf 16040583343)) (node (lf 1513271053890756686) (lf 7674728314962298044424) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547829) (lf 999889285820432420) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 954870335063883822) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 1035951067114553440) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 8191093036038052151308) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889590897)) (node (node (lf 122608365609119) (lf 1144019867797536832) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 720660606197432346) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 7674737325460087685134) (lf 130307497681061) (lf 130307497681061)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (node (lf 15503581351) (lf 6420223628153316507676) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 7231754255613330292744) (lf 876635) (lf 876635)) (node (lf 1144045712696983726) (lf 8781496943784004911136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 107212853608476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 1144006672785473576) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 122054918258696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039993) (lf 8707755023276515573828) (lf 2039993) (lf 2039993))) (node (node (lf 10404368998033204142098) (lf 954862086377865268) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 846775145363636232) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701911) (lf 882782501369053196) (lf 69825498701911) (lf 69825498701911)) (lf 3482023)) (node (node (lf 35736342749213) (lf 1008922877850550356) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664705601592) (lf 16577200160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13208400238163494748198) (lf 7674539170375017906196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440955))) (node (node (node (lf 13490135177) (lf 702645114081869848) (lf 13490135177) (lf 13490135177)) (node (lf 11342749833) (lf 7379508363183486566428) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478226382986) (lf 7231790284410349322248) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056437) (lf 122056528871456) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957683957892) (lf 107212987826206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 9150593969139103825978) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 5903624713299868942348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889492541) (lf 936857582734803014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 1112496869495832588) (lf 8389107771) (lf 8389107771)) (node (lf 8265145767599913156766) (lf 8707863078881247084556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244303)) (node (node (lf 106113677910169) (lf 1144031966183538774) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459212463588810818) (lf 12616958003) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15369576617) (lf 8707745989688981749780) (lf 15369576617) (lf 15369576617)) (lf 3490121))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 106113677893785) (lf 1117015865977405536) (lf 106113677893785) (lf 106113677893785)) (node (lf 7822338331541218279556) (lf 1112518862949941308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117019166727536808) (lf 8191291198819703324692) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1155085) (lf 878300893584719896) (lf 1155085) (lf 1155085)) (node (lf 1515689) (lf 8264979100320919928860) (lf 1515689) (lf 1515689)) (node (lf 13758931085) (lf 84671522357256) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 8781650066171335786528) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 783718703467708456) (lf 5838675991) (lf 5838675991)) (node (lf 466995) (lf 9371900858127027437632) (lf 466995) (lf 466995)) (node (lf 14967038103) (lf 81373255860236) (lf 14967038103) (lf 14967038103)) (node (lf 139104664527037) (lf 8707863110767084290118) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478020867438799962132) (lf 1026922978950807610) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107765) (lf 9396215820) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1071933685718958092) (lf 1843297) (lf 1843297)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1135033563021803622) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1112519963132674118) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 103364428267546) (lf 1941613) (lf 1941613))) (node (node (lf 1712271) (lf 1134990678310223896) (lf 1712271) (lf 1712271)) (node (lf 7315169293) (lf 9298122869240100470812) (lf 7315169293) (lf 7315169293)) (node (lf 14966972615) (lf 90169080578056) (lf 14966972615) (lf 14966972615)) (node (lf 7852564565) (lf 891802894763343908) (lf 7852564565) (lf 7852564565))) (node (node (lf 31337759285257) (lf 1116985075893731368) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564823) (lf 9371954905720602493000) (lf 1564823) (lf 1564823)) (node (lf 14295834777) (lf 7674566187574735667212) (lf 14295834777) (lf 14295834777)) (node (lf 9408965512754617893054) (lf 130857722298476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52229017165851) (lf 1008913531800387648) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671898730652) (lf 16577052686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 8265006119719660945432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 15973376110) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833839) (lf 6936714450018637217824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 900805696709787676) (lf 10134659219) (lf 10134659219)) (node (lf 12953444521) (lf 9371954882630858309662) (lf 12953444521) (lf 12953444521)) (node (lf 15101206729) (lf 7674737322161552801800) (lf 15101206729) (lf 15101206729)) (node (lf 974935) (lf 8781532987974186729532) (lf 974935) (lf 974935))) (node (node (lf 10805780617) (lf 95666840666158) (lf 10805780617) (lf 10805780617)) (node (lf 12416622761) (lf 9372063005305799114848) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 7305757406889440149516) (lf 6107586587) (lf 6107586587)) (lf 70926889394241)) (node (node (lf 122608365592731) (lf 1008916280780783688) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 16577151002) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 122055320911886) (lf 16443547845) (lf 16443547845)) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 6862972507520915324956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925325) (lf 8781280757807751200776) (lf 1925325) (lf 1925325)) (node (lf 62129856946257) (lf 8781532972581023940640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645553180693) (lf 1144000076588236828) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 93089501971846011145191444) (lf 1135002771931398190) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308434414017740820) (lf 999873892657643528) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114833147) (lf 8781587035567761784900) (lf 17114833147) (lf 17114833147))) (node (node (lf 6862900449933387776138) (lf 1026919680415924276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 12013600776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 8781541968785162420236) (lf 69825364418591) (lf 69825364418591)) (lf 3211529)) (node (node (lf 53328528777241) (lf 1135023663659057236) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526433) (lf 891811143516471332) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 7231844334202947633172) (lf 16040911015) (lf 16040911015)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 13154803780) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997190170861574) (lf 900827138058944536) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 483375) (lf 9297996768450533867548) (lf 483375) (lf 483375)) (node (lf 5436465223) (lf 6936696422425988169736) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1071944680835235872) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 864783496760524840) (lf 10671562903) (lf 10671562903)) (node (lf 417831) (lf 9371954901322555981888) (lf 417831) (lf 417831)) (node (lf 16711868629) (lf 666609719254876172) (lf 16711868629) (lf 16711868629)) (node (lf 139105000063164) (lf 122059750096976) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 1112511163147206668) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010214945) (lf 7231817309306648477710) (lf 70925010214945) (lf 70925010214945)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969251) (lf 136352529055856) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 1112511167710609488) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314408036) (lf 8781532969282489057306) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14027071629) (lf 711654512359882780) (lf 14027071629) (lf 14027071629)) (node (lf 4228243471) (lf 9298167905236374257692) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 738665114269679624) (lf 14966972559) (lf 14966972559)) (node (lf 16712114405) (lf 936838891037130788) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 1144006673658003496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 1144024264971518024) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 8781370831999322030092) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841345) (lf 1062971566440939614) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 1112479277846396948) (lf 4362592315) (lf 4362592315)) (node (lf 64328208785445) (lf 103363622961166) (lf 64328208785445) (lf 64328208785445)) (lf 3277089))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 1143997876692451352) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 1062971569863491678) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332567638062) (lf 8191093047033168429088) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1008892087766876188) (lf 14161240211) (lf 14161240211)) (node (lf 12886327464) (lf 9297996775047603634216) (lf 12886327464) (lf 12886327464)) (node (lf 6107603027) (lf 8781541966586139164680) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 129754989428796) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 1135002772938129454) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1144052852273938544) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 846753704350023692) (lf 14967070875) (lf 14967070875)) (lf 70926084087873)) (node (node (lf 8191075032088930599054) (lf 1117002668079775816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 738678307805233184) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 8707863079980758712334) (lf 134706081079461) (lf 134706081079461)) (lf 3408183))) (node (node (node (lf 1188989886728962057) (lf 3219847) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 10920724715757726105608) (lf 8264925057125391384604) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925327) (lf 6936615357632695353352) (lf 1925327) (lf 1925327)) (node (lf 1007733) (lf 8707755003485306273824) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 864777999202385950) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 9371846808334429126708) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295802005) (lf 7231763265011608305676) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 13154385988) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539877081226) (lf 107214464221236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 1062947927477813256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424395685918) (lf 8707800028486463782924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 1008923973604081750) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1614019) (lf 12013830180) (lf 1614019) (lf 1614019)) (node (lf 15504023753) (lf 7231862348601457147924) (lf 15504023753) (lf 15504023753)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 1117018065000661092) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 1112519962998456388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876643) (lf 1062930884510711828) (lf 876643) (lf 876643))) (node (node (lf 9961593105864873598982) (lf 1008889888743620632) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499749) (lf 900805694897848348) (lf 499749) (lf 499749)) (node (lf 7449731143) (lf 87970057289736) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 8707709969688055742500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 954855489308098600) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1144019866925006912) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 7674539165976971395084) (lf 15101255833) (lf 15101255833)) (node (lf 115457138711704186634747966) (lf 8707863116264642429008) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914386137229) (lf 1144021520219095098) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 1071933685114978316) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101206689) (lf 6936696425724523053070) (lf 15101206689) (lf 15101206689)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 55528894308389) (lf 139651063988336) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 14898937907) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817676) (lf 114359544709146) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1712265) (lf 783712106397941788) (lf 1712265) (lf 1712265)) (node (lf 11142328850567594819598) (lf 1116978477548830748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771784) (lf 103363220307976) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980549845) (lf 11006902308) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 900815592314437678) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639541) (lf 1144030862041284692) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 7305649320498383061004) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023743073)) (node (node (lf 86441664369572614550798358) (lf 1116999922857476160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 16577101844) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 8191237152325639897102) (lf 15369789637) (lf 15369789637)) (lf 3424553))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 11745419427) (lf 711654510547943452) (lf 11745419427) (lf 11745419427)) (node (lf 1646729) (lf 5682227753418909384712) (lf 1646729) (lf 1646729)) (node (lf 140203773452463) (lf 7305757417884556427296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074131) (lf 1035913685531148316) (lf 46730922074131) (lf 46730922074131)) (node (lf 417827) (lf 1008898683024703528) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 8707800026287440527368) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583224) (lf 7674737355146901635140) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 50029725442067) (lf 878307492533633076) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622809) (lf 806221308240166920) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 8191237151226128269324) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 1144024265844047944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567457) (lf 1112492472791433248) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 11342766217) (lf 9371729701549977747484) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 5682263782215928414216) (lf 1925339) (lf 1925339)) (node (lf 811091) (lf 8707800039481580060704) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 1008893187278503966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 1144013269855240244) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470535) (lf 8190993956846249820172) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846119099) (lf 114362497499206) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477275) (lf 1144013270727770164) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124085) (lf 806225706555179020) (lf 4094124085) (lf 4094124085)) (node (lf 140202699579551) (lf 129751768203276) (lf 140202699579551) (lf 140202699579551)) (lf 3326221)) (node (node (lf 106113677910173) (lf 1117010364661170262) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1062947929356861476) (lf 1613893) (lf 1613893)) (node (lf 15503794345) (lf 8707601874500905631764) (lf 15503794345) (lf 15503794345)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 1144039662764933220) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 13289021510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 7674566195271317061658) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 1035911486507892760) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 892989) (lf 954848890426392604) (lf 892989) (lf 892989)) (node (lf 7449731087) (lf 6936714436824497684488) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 107763145932836) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 9371900862525073948744) (lf 1564851) (lf 1564851)) (node (lf 15101239497) (lf 6051252709085342334988) (lf 15101239497) (lf 15101239497)) (node (lf 1148555360443678942) (lf 1062963869859545168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 846763051944411276) (lf 954870336271843392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905971869) (lf 1112492471583473678) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8707583856803861233678) (lf 15504023779) (lf 15504023779)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 1144050657881211000) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399367) (lf 15839158380) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574827) (lf 129752707727386) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 837755301926486044) (lf 1812111379) (lf 1812111379)) (node (lf 16040452239) (lf 9372062967922403770396) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756680) (lf 107761266884616) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443416757) (lf 1062939680603734052) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349909) (lf 1008901983371526190) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 1117015860944175200) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 8707601870102859120652) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 806234503587856410) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 108861181181966) (lf 125909316706469) (lf 125909316706469)) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 15503515783) (lf 6862945485923151052828) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 7305541231908302716936) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1076488969238724782) (lf 7674728328156437577760) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 1116978478823964700) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 9371846805035894243374) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8781541999571487998020) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501156891) (lf 954870335466537012) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 94905178124558541550665754) (lf 882803942382665736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 7674737324360576057356) (lf 53332690001951) (lf 53332690001951)) (lf 3514795)) (node (node (lf 53328528793629) (lf 116557561593940) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575613) (lf 1112519960582537248) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012120989734) (lf 84672327663636) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506491))) (node (node (node (lf 7379454317793297612932) (lf 878287699444989976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1384613) (lf 810733702350274588) (lf 1384613) (lf 1384613)) (node (lf 14027432133) (lf 81372987424776) (lf 14027432133) (lf 14027432133)) (node (lf 2007267) (lf 129753110380576) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309060) (lf 1116979578335592478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 1135009369001164858) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 6051198665889813790732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 122059079008326) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143888187405) (lf 900827140340645946) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 891811141905858572) (lf 4362575925) (lf 4362575925)) (node (lf 9371954918371161194654) (lf 8781650055176219508748) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260687)) (node (node (lf 12953329823) (lf 1026943873429831776) (lf 12953329823) (lf 12953329823)) (node (lf 1459221259681833026) (lf 12617932860) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16711753897) (lf 108861583835156) (lf 16711753897) (lf 16711753897)) (lf 3162443))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 1135030260728823904) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412634141899923931268) (lf 891820490371940420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878521512) (lf 8707800032884510294036) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 17985404941) (lf 864774700667502616) (lf 17985404941) (lf 17985404941)) (node (lf 1384585) (lf 8412553052910864777244) (lf 1384585) (lf 1384585)) (node (lf 15906480269) (lf 8191047997842755108872) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 999887086797176864) (lf 2023603) (lf 2023603))) (node (node (lf 5838659603) (lf 810740301231980584) (lf 5838659603) (lf 5838659603)) (node (lf 466967) (lf 1008911877164236864) (lf 466967) (lf 466967)) (node (lf 14430036119) (lf 8191020978444014092300) (lf 14430036119) (lf 14430036119)) (node (lf 139105000128748) (lf 8781713137456840015942) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88521223397525) (lf 102263910432826) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570810909) (lf 16577036300) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329681) (lf 6051198666989325418510) (lf 70925010329681) (lf 70925010329681)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 1017911383462019235) (lf 1144040758518464614) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535120453701) (lf 13959299123) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930661) (lf 107762474844186) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155209) (lf 1135014318682636312) (lf 1155209) (lf 1155209)) (node (lf 7315365901) (lf 9371909845535072895004) (lf 7315365901) (lf 7315365901)) (node (lf 16040714439) (lf 8191093033839028895752) (lf 16040714439) (lf 16040714439)) (node (lf 7852564533) (lf 114360215797796) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188937) (lf 1116999921246863400) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023615) (lf 9371972920119112007752) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 87970325725196) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841401) (lf 15838740588) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022421519) (lf 1026926277485690944) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135011022429913244) (lf 1071955127135223822) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162520133) (lf 8191093037137563779086) (lf 59930162520133) (lf 59930162520133)) (lf 3178785))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682161262724) (lf 9371846792941266337816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399365) (lf 16577839214) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 7231862355198526914592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 954848892238331932) (lf 10403094675) (lf 10403094675)) (node (lf 1433769) (lf 1144001175227334686) (lf 1433769) (lf 1433769)) (node (lf 1008921229322191048) (lf 108860778528776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040055) (lf 108864268189756) (lf 2040055) (lf 2040055))) (node (node (lf 12416458905) (lf 107214061568046) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 8255135771) (lf 103363488743436) (lf 8255135771) (lf 8255135771)) (lf 70926621089889)) (node (node (lf 122606218043535) (lf 1026930675532202056) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 1062947928685772826) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813)) (lf 3506485))) (node (node (node (lf 1188972293469052934) (lf 3473785) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 10920724715757726105608) (lf 7379481341585722294300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679499) (lf 630578723212591112) (lf 1679499) (lf 1679499)) (node (lf 70926084202577) (lf 882793496485330976) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7084387492795500675124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 8781713103371979554824) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 122058944790596) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043492070650799079562) (lf 1026927929504596020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 9127780360) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664186958) (lf 891789700623810572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227913)) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 936838887815667748) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 7674566191972782178324) (lf 15503777959) (lf 15503777959)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 12953329817) (lf 125353654616164) (lf 12953329817) (lf 12953329817)) (node (lf 56630687899719) (lf 16577495108) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255283307) (lf 9933160468) (lf 8255283307) (lf 8255283307))) (node (node (lf 1216014782356905990) (lf 954846693215076376) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 876579) (lf 9371783744745506291740) (lf 876579) (lf 876579)) (node (lf 6376005711) (lf 7231844327605877866504) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7231970443788607258660) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 878307491728326696) (lf 14429659287) (lf 14429659287)) (node (lf 974887) (lf 9371972915721065496640) (lf 974887) (lf 974887)) (node (lf 14430150809) (lf 5903651734897633214476) (lf 14430150809) (lf 14430150809)) (node (lf 139104597409980) (lf 129756331606096) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 103914386186381) (lf 1135009370007896122) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 1062947927746248716) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321425) (lf 7674539167076483022862) (lf 15101321425) (lf 15101321425)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 6778298403) (lf 138547794247792) (lf 6778298403) (lf 6778298403)) (node (lf 1477224663142154248) (lf 1062963873282097232) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1135037413930598604) (lf 108861986488346) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1712269) (lf 878288799225069596) (lf 1712269) (lf 1712269)) (node (lf 7449468943) (lf 9371954881531346681884) (lf 7449468943) (lf 7449468943)) (node (lf 16040714383) (lf 7231970428395444469768) (lf 16040714383) (lf 16040714383)) (node (lf 16712114389) (lf 122056797306916) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598984) (lf 1144021519011135528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543157) (lf 9372081006510169096264) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 720652914783420428) (lf 16711753881) (lf 16711753881)) (node (lf 70927023808625) (lf 1071978765695696990) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52228882915343) (lf 105562445316160) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 9932529684) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426180) (lf 8707709957593427836942) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326241))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 6420178592157042720796) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 130850474614894) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 8707601881097975398432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 891787501600555016) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 130854501072956) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608787) (lf 1135014320159031342) (lf 17044376608787) (lf 17044376608787)) (node (lf 16711688377) (lf 9372081032898448162936) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 7305793435686459179020) (lf 14698569883) (lf 14698569883)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 1117002671837872200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751483038) (lf 1112479278651703328) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 8781650056275731136526) (lf 130307497435301) (lf 130307497435301)) (lf 3424567))) (node (node (node (lf 10268778631) (lf 3391869) (lf 10268778631) (lf 10268778631)) (node (lf 1333096278779019272) (lf 8486285986010308657180) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1695883) (lf 7674485120582419595272) (lf 1695883) (lf 1695883)) (node (lf 958547) (lf 891800695740088352) (lf 958547) (lf 958547))) (node (node (lf 117108525670533) (lf 878307491057238046) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 9371954894725486215220) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 7305550241306580729868) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 8781650085962545086532) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286173) (lf 1116991672963498036) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1071955126732570632) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 8781587004781436207116) (lf 140202833862871) (lf 140202833862871)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 1008923977362178134) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 11006828580) (lf 1630403) (lf 1630403)) (node (lf 15504023721) (lf 7674584206371291693076) (lf 15504023721) (lf 15504023721)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773784) (lf 1135032459752079460) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217821735768159698950) (lf 936857586157355078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007723) (lf 1071938083765469204) (lf 1007723) (lf 1007723))) (node (node (lf 10671480967) (lf 1008889885857701912) (lf 10671480967) (lf 10671480967)) (node (lf 303117) (lf 9150485866255372320796) (lf 303117) (lf 303117)) (node (lf 5302181903) (lf 8191075019440519381000) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 8781496945983028166692) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 954870334661230632) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 9298276011418640646208) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 84671790792716) (lf 16711868617) (lf 16711868617)) (node (lf 140204578824415) (lf 8781650092559614853200) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 720662262378037388) (lf 900825487919087680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557138589) (lf 98415686975500) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709957996704) (lf 7231844330904412749838) (lf 123709957996704) (lf 123709957996704)) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (node (lf 6778429477) (lf 1135043454868357240) (lf 6778429477) (lf 6778429477)) (node (lf 13490512069) (lf 14899634270) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598604) (lf 8191291202118238208026) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1712289) (lf 878297595318222876) (lf 1712289) (lf 1712289)) (node (lf 16040452263) (lf 1134992876326748188) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 8707709954294892953608) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 8707863092075386617892) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 1008923971792142422) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 7674584201973245181964) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023743041)) (node (node (lf 122606352326811) (lf 1135012668542779456) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 999897533499818004) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 8707745986390446866446) (lf 15369789605) (lf 15369789605)) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 15503515811) (lf 9297870667660967264284) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 5903588682303826657288) (lf 745551) (lf 745551)) (node (lf 140203773255855) (lf 103364830920736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190509587) (lf 1035935127148740636) (lf 46731190509587) (lf 46731190509587)) (node (lf 417811) (lf 9371954888128416448552) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 8781587002582412951560) (lf 14698586323) (lf 14698586323)) (node (lf 1693423836756623416) (lf 108864805060676) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 50031738740763) (lf 900818890849321012) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405299277976) (lf 806225706286743560) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690034775) (lf 8707745985290935238668) (lf 53332690034775) (lf 53332690034775)) (lf 3326211)) (node (node (lf 1318945) (lf 1144024269602144328) (lf 1318945) (lf 1318945)) (node (lf 70922862534689) (lf 10737836064) (lf 70922862534689) (lf 70922862534689)) (node (lf 61029808365639) (lf 6936669407425293664276) (lf 61029808365639) (lf 61029808365639)) (lf 3359035))) (node (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 1384615) (lf 6862999529118679597084) (lf 1384615) (lf 1384615)) (node (lf 1794187) (lf 5903624711100845686792) (lf 1794187) (lf 1794187)) (node (lf 111830139851395718072385586) (lf 8781587015776552484896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309074) (lf 1008913529518686238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 9371846811632964010042) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672326) (lf 8781289767206029213708) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372081034554964132026) (lf 8191291226307494019142) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15944730714125) (lf 1144021519816441908) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 846753699786547212) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699514015) (lf 130851279847436) (lf 140202699514015) (lf 140202699514015)) (lf 3162383)) (node (node (lf 123705863954589) (lf 1135024766928781398) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 1062939679999754276) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983305) (lf 103364025614356) (lf 16711983305) (lf 16711983305)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 811043) (lf 126453166243942) (lf 811043) (lf 811043)) (node (lf 8486430125394151096454) (lf 13288529990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 87971265249306) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171597) (lf 83572212760600) (lf 1171597) (lf 1171597)) (node (lf 892941) (lf 9298113862040845713436) (lf 892941) (lf 892941)) (node (lf 14027448519) (lf 7231862342004387381256) (lf 14027448519) (lf 14027448519)) (node (lf 8389566565) (lf 8707745998485074772004) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619768329) (lf 1026927928699289640) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466535) (lf 963880278936961096) (lf 1466535) (lf 1466535)) (node (lf 16711950549) (lf 6936696424625011425292) (lf 16711950549) (lf 16711950549)) (node (lf 1148555360443678910) (lf 129757271130206) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 846764701413179532) (lf 963875882702389312) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864795044787683484) (lf 9529876494) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15369789603) (lf 720654014295048206) (lf 15369789603) (lf 15369789603)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 810740302977712260) (lf 1144052853146370172) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912455614601) (lf 15838666860) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574823) (lf 130852219371546) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 878304192388087836) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206735) (lf 8191237149027105013768) (lf 15101206735) (lf 15101206735)) (node (lf 991351) (lf 7305793462074738245692) (lf 991351) (lf 991351))) (node (node (lf 10805780629) (lf 1008913530592428078) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 1135030259722092640) (lf 8120639529) (lf 8120639529)) (node (lf 6376087635) (lf 8781388846397831544844) (lf 6376087635) (lf 6376087635)) (lf 70926889590849)) (node (node (lf 122606218076311) (lf 954873081494143048) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 891811142845382682) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8191246159524894654478) (lf 16443613413) (lf 16443613413)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 7379454319987958022172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695949) (lf 7674476113383164837896) (lf 1695949) (lf 1695949)) (node (lf 1144045712696787118) (lf 107762877497376) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46732801187861) (lf 1116999920441557020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 1008901981559586862) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849851) (lf 891820486949388356) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 963869285632622644) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 891811141637423112) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 108861046964236) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 35736342749209) (lf 116561319690324) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 846775147242684452) (lf 12953575585) (lf 12953575585)) (node (lf 16040911075) (lf 8781343814799604269076) (lf 16040911075) (lf 16040911075)) (lf 3350935))) (node (node (node (lf 1155211) (lf 756688309610414104) (lf 1155211) (lf 1155211)) (node (lf 101716168319113) (lf 7084387479601361141788) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906513101) (lf 8191020976244990836744) (lf 15906513101) (lf 15906513101)) (node (lf 2007251) (lf 130852622024736) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 8265042170506912530496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 7231790286609372577804) (lf 14967038163) (lf 14967038163)) (node (lf 14020102025499227553852) (lf 129755660517446) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537319477269) (lf 963872584167505978) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575901) (lf 1112497969007476748) (lf 4362575901) (lf 4362575901)) (node (lf 9371954918371161129118) (lf 999876091680899084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293455)) (node (node (lf 15100813471) (lf 123154631360608) (lf 15100813471) (lf 15100813471)) (node (lf 1459221260487139394) (lf 12617441340) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136354878750920) (lf 8707754996888236507156) (lf 136354878750920) (lf 136354878750920)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p32009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc00f8017001e1b1c36d86d90a5a147c289807d08620b242ee888103c603e407a82d903360e7444e89350e861ca44dd4935936e1cdc51f489d8106020400f801707961c8c0e882b702360cb20f1c08300fe065c0f1889c9103221c3a18737114a220445445dd93361d0c39b89e5110227a20f1c08300fe177406d80650ff6265c0f18dd4913b23043a1873711c22394440c6e507961c82218c07f001e005c03e80831116065c44e8431126a220449c88b500ca177606d85dc913b1b1c04180810042007c00b800f06620cdc19e8883110e0b6418082ff07ba090c0e885eb0236097c196488b810601fc00f800f01f203d40cd8397059910c6237801700461074041807f032e10c444589bf118a226e06d88939bba1fee682875b82e637a22eec08300fe31d46378c7688630934041807f0862231c44789d900ca041413787b70eb61e4c096812f02e205f462a4431849a11e42378be1086209bc13480650452224c1808883046a037c44d85eb0cba2274320840f1c0110c612687b10f661d843ac8839102610c403288930996177444e85eb11361a941fb84e08bbb1b14320840f0bb910c63dc875d0ff61edc3ad8793085e10c41fb8f871136224c2f5840f11393e1e041807f01b604c463a8c6f82e6314a5f0c87b119601943628105099609bc3d887b90ec21d7440c87fb09f610c420783f711aa17ac46841e788de119c041807f03ce2f8422884c7139224845158945016e14b428f8513049a227c4ee89f1067a0194082826f0f6e1d6c3c9812d01a2036c0cb88d897c3079c23c846f128a31bc515865d0cbe1b6c2f885eb0bca2f827b6c75d0f292f865078467001e008c20389c9124211e40108017059a18cc121823307822f8444f807d1ed92f86363808100fe149c10789dd01720fdc09d8be1065931be6378a2a9edb01947b64f8585b61b2437886949f070c7434a4f81846608c44b24f7f8466269a66bc2d905f931be490824d18de335c29185271392019444f4cd780fe020403180b903ae11dc23784670046003c4ee8cd713921014032889f0a3614b40fc89f113fe23e42bd855d1e1a10b47734cd78db21b6c36385290be214bc28b89ff143e227c4f886c3020a335c3b088191e8e15542ae855b11f228cc1e6872299af0cf43c687b1025609a406880dd045225ac180c2d9060131be490824d002e003c7bf8c6f0a5a147c44f807d13ba0cf413787b70eb61e4c7c04c6f810601fc4ff8cd70a3631bc0588f7b032e23647c1858d1c6a380c0bb8d689f0702046cd82af1cfd31be4ff847708de020403f8c6f0b0e02e40fc857b19b5335e490824d002e003c44f807d067a09bc3db875b0f2631bc2c6812f1f0204144ee850d13e131be0408cd7055e31ba7c0c08100fe02e40eb812f0262040c06d88f903e623627bfc5290be214bc291851713fe287c44f89dd13e21b0c19e84cb020a09bc3d887b70ec21d6c40c879309f2162c0974f7d8dca1c1a7bdc017001e3de60a0807c9eef0a344c54cbf88aa01f265cc40f1971079e65f863b08ee11bc233808100fe0aec4908a2b0d8e079c0318f771392019444f851b0a5a0b2426389ff135e02e439c874503f228cc517857b0dca1c827bbc5f10bee14bc50f8a0f113e1b0c127833d1e6220e43b087b1198308cc13441e7924218ec0f389c90be217dc2978a1f141e227c361824f067a3cc41378c81907221dc3d841e78d8e248415d863b08f211bc64085eb0cb2287c361824f059226bc19b826f0f621edc3b0875b10721e4c2ee840f13e2144c28d89ff113e1d140f38a2f025e1b9408187210aea23e2640c4250db2005c00786030caa177c5198c8100fa14b46604f738e7226ba640ca33190233064ff87391ef132065078467084a003c01184070d8e11e423b807f003e147c28989dd09b60fdc62d8b5d0d2a320437c862f198132060418c8100fe316c51786eb130e0d6c657870319830a7c6604cbf88ee11bc23380810046005c0078f7b084a3ddc365825b05860ef41e583c9124228ac4d78a3311f217ac7b98407141e27fc296851f0a2601f444f89dd13e2160c03283f70aca32fa7bdca2b13921b1c29489ff1ee63de616489ae9eef24845158a1f049e1b1c36182c9135e0cdc7b989ff0a5a147c289889f13ba27c40328105081e132c13784fb0f623dd643b88189ee71d1439c8a2f14660f2c7b8c6e50e3d3dbe62f8c5b084e31727b6c07f18b20a7c654478b8442097a387c84b0f150bee16c82fa8e1b1c3c33d870c9ed70b6c375836a9ed30b6c1b247e186223d543f04f67961a2d043a48b4496932c445a4872d16953d961e087209e77140c20e47ed90ba1fb227ec6c509f91f0601c8f3a856b0ad418887c110ca1f3a20fc3ef083d042e086810b0af611dc0154f6386860f9a7b0c3e90b560ff27afc25704aa19723dfc6b30d291d563aa87be9ebb1ba43854f5b8a921a527acc6190c651eee43687ba9e933d243dd4f578a9a11ea3f8c86b0fe13d5643b87ca9ea7013c0484f45879a1b947a24f518ed63d3e43587769e9b21ac3cc4f4b8f363d2643687789e8f132c27c4f458d9215c43904f438d96094c1964f41878e1bc41b44f3f8d4a18a479b4f3d895e027279dc485080d3ce6364865504b617a279bc59b0b613cd619782d1046e0df41734f33850a09dc1964f318b361762368c6bf0da1) (ReplayFast.packedGroup 6 0x1b94482896086070b64181436581060b6c1b24c7f84de1b54632c7b710aa219a5f4c2d906860bfa51bc74714071d2c4d749ed8b6e090a4e8c961137f0cfc35f82d10d3a08c44c9c6d505ce220443041d1877e072a0e6c1cd064a07424c5c08300fe065c46e80df11252546265875d102a138a4a4c1eb12731db443687a8924b1a2438349058d6e1c2a449c08300fe224a480c08300fe349c6f481771c3d1e46432879086cb0eec1b248f58d7a0e64385489d903e20fe42a883e9137222c09548578ec2215c33b48959eea1e32445c78f110321c43e1485386320c540418081039616440ea47b58de21c82321c7610f960c4211ac7e510ca1ed20f3c8771071078e040807f0b1e164405c41b983ce078c49282350c8606e23fdc85510a5190e363852d0a36246c3a68741121a24a41e086e502161c820dcc2350c861b6436d847908ce020403f8c6f01721fec48d874d0e82243449483c105920f8c37281b90e1217ac31947fb803e005c28982150b2231fa321c6db08de119c041807f08a2131c2ca858f0a5a147c289887f122a22744458197113622c211ac47908de020c03f892d0e6a1cdc48d890d0a5a147c43f8915042a0b2432f89051116065c32188b101b61fec6ef41e383ce078c11a889514761cd439b8729140626cc51b847708de119c040807f0046007c00b800f042a02e422a8c6f0c0e22043044895810201fc00f800f11ea24f44808737134614b428f8529110e31bc4cd8997017201942c881ff041623b444a88c09203020403f801f001e282c296851f0a5231bc45489e913aa02e4032859103fe082c48080f51272239249ec74d0e6a26ea47ac9490a5a14bc28d847708de15e4041808100fe083c4df82c91ef604ec0e6819711ea1cd4472890113aa27e40ee84b30aba39ca47ac47908de197c23b857911ea24f450589ed0c86159479049498106020403f8c6f01720b241ef821507c63da449a8735127a0a344c0493592a20a344c948fd8736066a44ac0f5127109ae3198706846b08d44a48c6f04d622541e081e3010623f463283e31ed2262c164893491fb31bc2f8851711f906e6364847908de008400b865d04be1c8c38f81b9138f1a3419648fd87821b2423c847708de31940fe82c90af6197439148a58f6e21543c94235929231bc13588950782078c0f38cab046a319404183e31ed22604164828d127908d66378083010201fc3a082350de21b9445289d111fa263c0328c8306b632cc1f180b8846b0f04364871f046a11e423782c90cb906e600f80170a0a06e211ac6c907821c8438f86d90db631bc010800f0bd6177c2f28c65197e0b6412282351f022fa211ac2d908f2119c33484b3138e255c11a863317e932fe00f80170d2a0cb427f81b98372046a655cc6f0d92280c29c88a30a76181c30489cd0e821ae426a859d0966019451b8b610dca1a52637c017001e32fa4a4c26b112a0f040f3834d195604ec0a283e7059238046378a030e822522700c6c908f211bc39087230d1a339e634865c9293252451b838f1eed32ae0f18895137f020403f820f017123f63a084b313a1042e23b846f010602040118021002e003c2bd810b03f6072a135c8950782078c237808100fe008c00b89bf0a56084c1a6852d0a4214543038609083a27d44f0859d1e72252412680b90d8a1b24041808100c63dec09d81cb11fa042413587b10ec220647a385550e421c8c3468c698bca0cb2135c26f04d60cc4114896f17c31aec18049bf802e003c65f889503c6020403f8215017124e606d8c68912b079c5f089bf112a08442c889390db6144c00f801718ff07fc08d8c7793860b32634c083010231a463f81af18e9270e36483cb0e421c8c34682b7065924e636489b30e8628dc3728721079624e24dfc017001e11540a2807c912b079c2188be103c60b344df86e50d920f2c38f87210caa0adc36d847708de119c011800f18ee32ac3a6889519ce15ec28b850d0a0614144e18405065a01945b08b5d1bab109c5af4ce7912a008400f800f037207cc19688cd05b20b6c1bf823f12c203cc1cf823101b237aa655c6d90db611e423b84670046008400f800f1346221c65585f70a46145c12186330b46269c7bf84db0c522fd434a4cab935611bc00b841f132e12cc0328b61198a0cb42078505133d31de23b846f03f2146c2bd4be18d92078c0f382cd07962f8421889bf0dca1c846328c6f88ee11bc0418081002e003c22a807d0276146c0e5857a98cb020403f80b897c30b340f1808100fe005c0078be10a5a14a462ac07d017122761e586c90e421a3444e4be187961b240f3808100fe26cc3a18a370dca1c7c32a860713b3115405c49bf937e1d343a089b6937f268c3a18a06886326cc3a68a0283c7079c237846708a2131c2c781e30c0e1b2c21889bf13661d0c51b86e50e3a1c8432a8939878e24e24dfc6070d960f047b287230de2195449cc98b126b0a344a4443183ce11440f186070c1211bc23384c70b2a11dc011801f002e003c51d87370e5226cc51b84311103148428a834d080a136c20e86b30b3a1b2c23c846f0042003c164865f0bd20c7c191869507ce1c0c1cc85dd847e174a218ca3b139a182423c846f00fe005c007807d1146019416489490cbe190c632829f052e339c2e18caa83c711442378467098e163c2ca84b10106)) (q (ReplayFast.packedGroup 6 0x3ce4498824d10a90ba616886bf010601fc36a88610eb21f0c174836f0335078e103808300fe065c0a081e28ebf1d7c3e44795867e0cd4483464785a20ba20e8c1b901fe14840e888c70d36145446584cb0f2a22c419f86bf10d10d963ac836483a303fc108879501fe145429081b903a2224c09b81430282191c0f1883912660cfc63b81090d7e1f2c34d86d510be1d8440c8f470aca26ec3a48a3290ff1b24372871c9073267c3a489f08c8f03fc0dc88930282078c32347cb93d21ccc4cd4647810602040e6883883a31e540e8889286cb204c27141d181fe0d340e88521001e119c011852b080a14542378017083a11dc041801f028203ec1cc836507ce0f041df85830c8e244448c890b125a23a40a885651c5238c42148c868c8f007c00780ff0a4203ec1a686b707320f9c1de83bf07820c9c1918365004614ac28a846f002e10740dc833f08de11e43858689126a197c39785e913ba251447c898713e2287c34d86470212159416987ca83a31e5407f8521037227940dc89b7037203fc4948515129a074434d833f0d7e27e443dc4cb10d31b54271886110a721c4409479581fe1e5442988b08f2b03fc28a852b0a4206e435f833f0f2a214c46388c511961a6c36a885f0ec2206410884cb0d7e21a420788d50d9621ec45681091e8e15542b288e50dca3d94460874911b121ee0418081039a04342b881cb11ca0efc39988c090d3020c04084fb09ee04242aa81cd1159214e108833a8f2b03fc0dc82111f1e0cee0688901010601fc4bc40ff83720cec07f8795147e1cec5194795837203fc0e8c72f0e4e28ba07fc33b037203fc454872f113d03fe4c0887f042a06e44c0833b10fe19bc47881d1121a03fc7c4897e81ff21fc0e8890d01fe2604337851d11ea01944ab8f89118919be10688fc83a321fc4c0821501fe21fc19d89810372007c00788fd01ea147447a8065111d03fe0dc834110fe260400f800f0cde1e5447e80ff01a203cc07a812d07320d0c28583e7077e3e1a07fc98110fe06e41a0866f0f2a23f40418081121a214c09680ff0206224c0e888ac90a7260443f81b9068219bc3ca88fd0676020c040807f10d2214c1df81cb07ce03fc1b7887b025e22e44bcc17d02e2345a45cc9bf117121a61a0886911e3239439788d890d30364475810303b204ba3cac1d7041a0804098812f01a2040c48688ad01b223aa337c1b906821afc3ca875d10d219bc34d86d48cdf21fc478866f11fa007c00780f5118e24347c4895a921b0b641cc83430d6e0bfa337c8f10f2a1d7443481b9068221fc19d89810d9e1afc35a851d0cde1cbc36a869d0c1225d416c839906860bf42e1870c8cdf28cc285866e91fb020c03f88fc8cdf1e543ae88690f1a1d8440c83410d7e020c04089f10daa041433784f90aaa15940e688f891eb0cec0dc892d0e5e2482478c981042a21fa447c9d50e5e272243fc33b037221fc4dd872f135d21fe19d81b90e921ccc5194655810601fc00f800f01ea03e41ce819a867706e44c08c7f010601fc47885550b1e16442b785710676195443f890d078221ec65f83e703360d0c4588f89120d21ee43f801f001e0e6c1cc88b1120e03cc7c446558372260463f88f10b1e16442b885550ade0cec32a8839110e220c43d8cbe9107020c03f81971f1a230243dc887010601fc4418953073a0e4c17988c112f207640a88d0f052e386232ac6e510f63e1c62a86550d6a23d438588eb11070dbc4df487b8dca0f04041807f1f1632fc1f3819b0e160d0c43d86b51106224c06f888e9f170dbc1cc89bf11053156040807f002e003c08186550a3a315232ac6e50d920f0438f863b1f220cfc00f800f1f2a0e6c1cc80f512fe3e2c168869d1f1219543e588d49f2b0f0437286bf010601fc65f83e703361c2c1a186970daa217c3b0881912fe3e244638f4711953e2e03f8083032e0e647c5897f92b63e5445c433b8d7e020403f8017001e0f443a4833b1072227c4f88f970206077c09780b90f1a01f43b0851d10323d1c4ee48f18dca1b247b28721078e0f2c4784933921a1d2449048f191e21d244c3828d128923c64bc828d126520e6476874911f11f2e35f824f0daa217c3b087cb103220e418885d90cea13e44bf83b711e13e6643b885e98ff253463f4f97810201fc659c063017131fe0dc89b7936e1cfc39d89ae936f28bc3a489b690ab0cfc35f8c7e8f6f21543db494d837232cc4a649e593ca1cec4ee494d859225327cac0db112532ce1e08f9103720a346594f93810602042b881cc9f23020c16d86f106d93e3e470873b11b13e360ec89009f170d0435f82d10d3a3e2445a88bd115a09341da810306221f2c3b0885f0da93e2606c8892925324a439d89209f0f041408188f0929b251439d894c9f03282c39789fe9eff037c0a88ddc9eef1d1c4d74981837226047bb8f7b93461d244ff486390ca218a7bbca37037138061e684ff0af526060dc8981140f281c4ff873d145d281e39d8747140d32ce4c7873b130d26060dc898106de0e646598961937e25843a3896a996706e448d8747124126064c087470e7a1cc46594cbf803e003c372870b0d6a1adc07c4cb388f2119c5198a2f0e1a1b943198cab8d661c2a4c0ccb304120d944c08cab123532ce1b289811236020c03f819b195723341bc89ff0e5e1cec5058a07137e) (ReplayFast.packedGroup 6 0x3a41a382fe910701a43bbc77710d61d8a43dc5e504bd2016402845c908b1b5c4044819896e204e3ba87df101d1d9e42e87668fd70e241bd88bc8fc721b44224477832e22b2085c47708de042c1e085788faf14542c1435d85a605441ae47cb85a60d723e4c319062a072a3e1c543035e056a3b0c0bd02b51d663bc86d790da1faa337c76b010d17d60ad84c99e9a1daa19dc08707f60cbe3ba87df0fdd0bf63fa885d0ef50ba6412886b100d081e7a8808e83ef21dc3eb41d18d7e1b5a0dcc109111d008e1c98f6a803f074407f847908ce020c03f833b037226bc011851f0d6a14842858a2b113e27c41a08733020a28cc3728f450e161c1c47c836f03be007c1ce896b0c661a740fb8591032e034444941f78bde1f2200fc521113e3d1447c82e9130e1ad437287070d9211e423388d902a2007c0f185910e421d8418a80d912d613243e5401f8d6a1b9438386c90a4211e4233801f001e13a42fa80f280470cec4ee80ff03a206e44d7808300fe008c17e8197033a075c0fb820706de0e7447c889f12d60ce408186a901ba224a17ec023067603fc0e881b9135e11e4233801f001e0cbc103819101f21c3416c83450d6e0bf4264c23b0c650cbe06889dd010601fc0cd8655073a14b428a896b145627c419786a90d7e21ea011c33b01fe07440dc89af08f211dc2338023003e003c46c84c903c603d407d852d0a2a0b6435b8a2b09b61ccc51986c90dca1c1c34a85b30c65132619d88d913ba03fc0e881b9135e020c0eb84c90cde204c4c382db1ed61bac1c9836f06da25ac1d5832f0d52191c3e187590fc60f62409c1d106762774264876102a207fc47c476181063772337c01f001e04fc07a44c981b6084444f41b98106007c007866f11b206e44ee87611ed6261c26482130402227c07a88f901b624340a8896b06ee375a264c70d08f2119c00f800f03c6132407d47618cde236400f800f073203ec3b041b98cde236400f800f0a42204c28e80230a421ad4337847908ce007c007870b0e1a1a2c26480f3037213c2264c4c90c65204e1cc821501e6078a19dc0ff05960cea3b0c21503c51d762c1859689c30c940a544c98d660d2c16c839904760bf2218cde519fe05cc6ec433b8862074407f847908de119c0118017001e0cec4768f4513761cbc4d985fd0be6147c28985f9132e107420289ab0cb2266c4cf89a7081e18fc1fb8edc867710c40e880ff08f211dc23784670046005c00781a1099226cc2fe85f30a3e144c2fc8997083a10144d5899b133e0cec4d3840f1376160c1fb85651db1132621881d101fe11e4233872f13761b2437284c90d6a1c1c27085910f9217bc31944e18a16267c23780170046147420e89970a42221c35a870708f2119c44184e90c6617bc2e185b313561a54207876089931b94364847908ee119c011801f133613244cf84db021213842aa888f066a254c35b87070beb18cc16c85af8b661a52270c99b0992267c2658023003e11dc26d869b0d7e1f242d785ef0bea1adc4d3899712a60fdc19a86d509c22182264c69b0dca1b2435f85110a2a15bc4cb88870e4221fc3e48341064a178c2f786d50a12269c43084c907ee13863ac881309c117ee08484cb09f510c60e880ff0e9210c437286c908ee11bc041807f0046007c00b875d0d6617e42f785fb139a288c20f87c90b2215bc38389f50b8616cc20787610d2a136c27481e311351d8603f8be5052e2df23aec6e5010601fc3ae85290a3a14ac2fa89e111461f242c887610caa065c35b898b12fd1f2637286c908f211bc3e4475d88f211bc2338023002e0cec2f989cd0eba3cec2f1887e8ebb284c37288190cfe1a5c35a86b713c225bc1fb875d0d9215bc39083250a111d764f089f509963cd43e3875d102a138244dc19711b9224e44d864690331b943b0c47908ce09aa2d7c6e50d921c8443f831d0bbe1a5219dc6e50bfe1aac19d870688631cdc3a481d101fe11e423784670046005c0078a3b0bfa17cc296851f0a2617e420389d5083e196451388a913d227e450d86c30b361a94265840f020a0fdc27d8edd1032198c3b088310b5d074646a81d108de03fc46a84310d8e1aac2f9802308f200842fc85a311260b1c32e48eb88de119c474c451098d239614b8eaa91ab0b2c07f48b985a21a7445c48c18a0615ea45cc6bf066a264a449c6e50e3e3e0c372847708de21fc700871e8f931c8443f879587961972218c43113fe280c515443188621e543a389a28f2b1d243a589fe83a31e544d181d114151e5649e8f7314650cee2fc863283a31cdc4ff41b98b82101a07fc1b901fe28dc3e440ff83721f2439887470f2a0cec0e880ff069a248451983c107ce0dbc1cc8960911f1afc34d8f470daa3e6440c47c98f2a0cec0e880ff0372246c3e48f81069a0f041f3836f073227423e4c1b903a23dea3cac1d103721e543e48f7a90d309a441cc3111eaa1ec23e5c6b706011f260dc874b1eee1e5610780fe867706e40e88a0683c70cec44941d181fe06e4041807f03a2081c0f1819685d30f1c7c841e38106081c04081e3039a1454295852101a203a4174869b0d3a256a174c7950d7e0ba448a887b12310ba63ca846f002e008c20e86bf05d223ac4ad895712be042426586d510be21843b087591032204c7a384fb09ca1594214840f07ee25d44b489650b3a))) (q (q (ReplayFast.packedGroup 6 0x3efe0b58fbd878a20927ddc5cf1eb13ee60228068865f0cbc0434fb7824201a2144c4a705113ed62e087c09f67178c3014fb1890e3ebe01b808893ff18644ff470f8e1e1dc27d6c5e708413dce2418f729f57126c0d78092865f0cbc1fe4fa98c3a3e9e30d86949f4b02f40bb87c29f4710547d0c2a90baa19727cfc5a507f93e761f6848308f53e6e30987d09f3308cc03548ed807a23b27c7c4831f1d3e5e30c88f89f07126c7c14f958192136a7c8c02504853e3e2e7896a93cb279417f40fd882a0bf450f40f781fa004407b4f8d8a9e1a527c5c27d1f1300ec121802501e924b61e1882489af135c4964f879f0e021a4bac975010d3e1e3b7876700d13e0e0d7808e9f031dac7bdcf4f12513dde7a88a1e9ee7170450d4f718b82112c3e0492d8dd224b27b2c437080d3d5e01f85cf08153d561e386f10e4916be2df85ae9ea7110441a4929893a24a27a3c45f107f11b431947cd907e1f327a0c03d0b823cf6276840a8f3b112c203445d8f3a117279dc3e9009210a43ab87ef07f53cd66ec8f318c3a186c76ec4e709d61a523bac7ef0eea021a76cc507023538c621489ab1c3b08cc1fe4e198b8618ca51fc03309da28fa700c6b50e15376624185c10c65375e08881150055343e7a7808e997f1de40474c818d7213c263fc68f0ba531de2f1841a98ab12ac7ab4a3f889a101251dc0550055143e287841c946f140c20d4a338c221f42503ca0707f924c61118930945f200c41d441789e6105a515c2210055289e2f2865c8b7b16f42e88694827b00ec09e4a23818e059a4ddc6110f9d23e625388f8935f011404749318b6e177c2d14929808a0abc04848bd808a0242451c4a900b6027243bc87b065921c6141807c90df1bc41e3836690db06bc3e18001011d21ae220841e8513178c20f427584ea0a22432c48d1375217624689ae90b712ac49845fb8d8a17ea42cc6c311451d6e0bb875a906b129479d48338d863cc22edc6c30bb5176636185d887f70fa41fd43ff87d20ffa1fcc3e907f10ff61f483fc89ef1b1427b44f98d8a13e2417c6c51e8d1b4e35f86d28dab1afc36a44fb8d8a13ea38ac6c10e29105e1f5841688230fac208441587d61052172c2d105c90b9e16882e685d70b44175441387d6104a412c2db12511f9e25388bc8f2f1f9c3cb478390ca1e0a3efc86510691d5e3ef87568f031f7c3c047d190da1f42005c86d001520864178820902b20bc40a479f905e1e7a401c87110b12006438886e8fff21c441947d990e21f62061c87701851d4e42e87528feb21743fa47cf90d61f3a3a7c86b0e9d1ff643588248cef216c33b445d900611723e9c80108b91f463ff845c8f9f1ff422e43118fa60c423e6c7d106211e0e3e783108ea31f3418840c38f06030a005c75100151d5e3ab800a8ea71d4c005474f8e9e002a50fc4971ea5286e0198406913f01fc44f4a138d923dc22c0c3ed0b01282e3648f6482d3020c0b44165810605920b5c08302d505b6041816c88470fbc211441b87de106a425c0811e790276040809c8e3b1b2438e436d85b60db21b5c2db06d51c9636487248e3f1b2438f41678106059a26dc3f109b5022603f8088880b0fb420247238d921c8a067c2df019d0bfe16c82fe8bd31b2c2f4442187de108220ec3ef0839168e1f985a288070fb4201440b87da102a204c3ed0811101e1f68406844f0b7411345098d9a14223e0c3ed0f8121264248829909620a209ec32d027a0bc40794a078dae1d92501c27d048527fe253847a909b1294460482b905621324fcc5b50b8a1a524fac7130c9927c625789e9857a19724f2c03b0485278602783eb0eca1de43f9806900d6023c0488413020a0ee44eec24d10d1014e028805293ab1754301405380a60cb24e8c60d0c9921a60358069067a21a24e6cc8104d1272621389b309711da63ef8768937726cc4d749b789e6047429949b390121db404349af885612e24d5c04900d5268e2288538933f0a0c121424985020cb2120c249002609024cdc1bd06590a26144832c932f03e40cc481d932e060440e49979a4a05ec70e47d586221f9c3ea479b90da1e6a4a9c9531ce1218e43186d093271824303859d0bd1262e3558708930f00c4141824893030fb423e840492ff351c4bcce5702e638924bac7650edb21b43b6496f8b1e131a4b5c3ed007e101a488c083122125a616d8f4092cb26944de873113692586377872092bf03e40ce495b92b606040ba8d1692b7349c0bd8e1e86d30b6c1b4483d90ca20f24abc4d50d29216642c867692a705d471a494d8036090a3d2c82f0f4920760ba8d148f0f21b43c3478990ba1e223d3c86510390d9e16d83668f331e6443587a68f5f1f7c3d7494588f624f6310861f0d2924d6013847a9267047407a49318e3615fa457c8af03fa230a496c6b50d2924a6375836692430fcc34a491b85e203e248cc4570ec11dd63ef87748f5b212c3d6491587da121401c85c9080d2446063854d02cd242e36686c90b05241e231845f12031b34364857891fb119422f88f98bc6197247ac0f5072e03e22fac173115202f42fa479d90961e72478c03300f923b627680f491ab0b7c16e802a917b178c21b841e915305f404348a3849e3cc244fc4850111160601f84088afb1604235857c913711b423a857a8f6b1b241e387b48e431b24390488785b2) (ReplayFast.packedGroup 6 0x428e01d80f9004a0912850c49720dd427e24984b6a13b06bc4d7509b8d6a1c1a573c571079a1c8a1bfc37f07060de45735099808a343c035509780b621aa503ca072129423e076908ea12b10b4034509389260242848c49311070114441809090db3d347a7849b10d9044e089802aa11f1af4180408d808a0232846c4930125422e0278497012921d624984b88ebf1d7c43a5089891a12e2843c47508d6421636586c90cb1420e022806aa103017420f507f807603ca7d5cfab0f873d2c3e1507d80a601f283dc4050ba541e630684910f9d081e0228206a0ef0684279856ca0eb06842bd5073809e1052801c171200541c6389856aa0df013c209506d902612ea835c04513bb22f4047806b00d20ee408189dca0d30bbc07950678092104a802c84507f5038e0908171017a038c3c28f4f1e9a4012445c44300fa146c20e463985d6222c096426d849e09b2318c63108ca18e2832c06510a915be2b78a0aa0c715340b442558056235412a832c8dd31b9c374847a9fbb00f421a8fdca0c307e404c81d2a0bf109c25b505d8d3a1b521b4c3bb06d10836106839707cd416e1ce8886a08f124c25c90430121410630c8634a04f1b94390500988fe131a7c5c1af0a86409c04749cda06a2172093cec9208e049c65a47d38e262d023c9c4db1f4d049e3c98127091a124c04f8daa824f3b1c21281271f1601243e987e90fde1fb47a78769101601a425b81e1135e027c6d647d387d20ff41fd85a50d4a01245fd8bff1d9a3d64767905b1f6e37dc01a8089013e062c8208e250ef21dec7cd87f50a8a175c20a4127884a3e2c4e680490fd21fbc3f687f10ed2202c20a841300d201ac25b811f024e16243e949cd87fa169c7b089cd2012416e3b3880b096e415e2c68ed0a0133a4c0248fb707f60ff43528037011237dc5fd8bff0a8a062c7124f8b8156395a6a6c4db1f5120f63358851107a1e9c2ec867509f11f4e12783e90c221f4c26884f9103e1edc14c826896f3047c40d49cd87fa0fa43088f610fa22734404866510b92dde005821f8436087610f821d0ffd273602487650fe601a40358415067a27323c9c79316ee12347634b77884a3e2c6a2804916f22ddc1f490091f6e01a4035811f20ae1b5c1fe83fb0d4a353440387f1082a104c2cd84cb1036138c40881e710ae21642a08f9aa0af20246a650098ece202c6a6c4b70b1a35327c5cf8b1d8d1f163db87c49f1710940eb80491f7637dc72a829f0eda1b5c766808707fa05bc4bc85a50106031c319846d08e611d47f68f3ba012288a3ffc2690ffe16c272ac0491f760fa43b287f3101201a420984b7023e16240f2808706761dbc40d87ed0d4a0ff23c9ce551d8e109479d8d4701a21e4c3b686d7010e0ff41fd816f052e169426e8e571d2604fc7c54f3b9a8e37dc14f804907d2395c79d876d0dae021c1fd80db01ae01a4005876305163d3c50f80a31b593cee5ff8bfb00921d943f9806900d61054092905701b6034c79d80a3043627846d6505988ea18ca3c9c0490eca1fcc034806b082a104c082833d0256093c3c987b7052e09a282bc24f07d2021c19d876f09be1fb414b83fd04d23cdc3ffc7ff0f6541562a690538316288a0a3d03b096d04e60a381390659343e6878762a0a3170c7c5504f8d8e1802826c21900153e9e31c86330dce3e9a30ac6150bb1412e4868240a0931d4c3b7504788963b02822cd0f100d410e3c0880ea083389481e8daca07f1f3c4034cbf817a32fa81ec1a3011d40ee3b4880e9bd70a5c6f5503980923eea81bc82502d939562498e54a06b1fd44054e55891a39540518daa9fab3f5427c5033893606b4049494587de2512818cf4f012540be00c807ca05b15340e9502b8dae0fea814c6190cbd409e3c088048eb3125c21489af0eb20ff2488c1c312210ed63758368856b0ed415a4f9b892a3e6a812c6d707f9408e2ce8694a04300d42428fdaa03f152c23d501d809e125c047501b8a0e1072499c3fb00d213744994f73889e3dca7edc44b1fb53ffe2768ffe928b129c4a24fbd82d63ef40b3501980aa0fbc22188349ff701547fd50179e9e40561578a1ea027086c005501188820a22807c05b1ea70fbc7a9500d817a3f92805c6f1078e1c7a804c3c502d51f863f083da8b9715442a785b98b72172c34a500790561dfa802c0451231400e0228fb70eca1d8c3cd8f4f123140060d189ae9fff10d42024cbf87d6013c0d1800b197d3ff603382e104c208fa113c2570b42089a7fdc44505113fe60d08a229fef052409d832c9feb0d1c17f4ff387ee26a27f8c6131009071e0e381c906593fbe063816a9fdb11ec0b586f306cd3fae20284070b6a3b727f4c32d0db618227f3c23900553f960d2854302b53f8e1e882cc9f7705f44ba8fb69237050c48d405780ae0164196499b89063eea33bc1c11335151e0b581c1104915162a2854709c6205433b49cd849e273442c481b899613e42718853103528fe2418a3e9fc31ac436d8cd69fbf00f47eec4831fb713b420247998f3207aa7ecc6430f6209ba7ebc143026e0cb27eac7d5104527fe1f789fe9fa706840474fd19f963f3e0f587ad0ef93de60178f789f9b017c1964fcb89363f2a48cc1a31232023a7e5c1ad011d3f2627f84da9f8f013c24b8fc5834605cc7e1c08f1ea2021a7e0c2af0125315630c808318a9)) (q (ReplayFast.packedGroup 6 0x29fc1348737046a0f6a2dfcb530b7e11d45f34b53852e2f222dfd1510c6618d42d985bf0e06310c5b182cf223a31245a98f8ca2a3118c5f3cc4318922d8e5b18be69893454488e4b63810e1db44048b6297cf0a5c5f34b6389222d8c852858d189145460b7817d14462eba88ec1731781445e3a7876293eb12644fa50e1899202845cf50c185e60902176c1df05d918e619986389f17126c7c54cbf892e32fa7f5c44b1fd524660b88918874b21fc1d250b1893643822e6c4990b99281e2168a06a0df125c837508f8e764472839c58f216108361a1820ca0c30f2483040c385ae030a330c3bf0cc1417624b90729fb700f47ed505b866a41727e4c5491f913ffe01e8ffe9ff30e6488b4c3580724302205c48508152f5e1a3908e92631adc82d47bd8c3e24c23aac46d0c6913268b684c917f60fa416b82d516c601143a7875320921d8c3f487bd22b60a5c23f8beb184e09f41208a2f212a0bcc06d8bae8993454430c8c43093a11d430580b107d20b4c16a8bd7055e13248b382931782013c3aa8c1b0ee61dfc04380931ff230d28a8d15122db170c8b2c29717d5454614380b117ae18cc23f8c27189216348b2849307d20b5c16a804f22a2417a8b5d1690971132616b82d302e613224f2c9e5048145a642283fca2cf0b5c16a87530ef60242445c6030c12222c2f45165983601542228f7918693fe60b78ff897f70a6c5fd5163877a429a8adc2d305aa18cc7ac860b22b6310a8afc10d03a513260d180870992056261acbaf22be02c461a516184c20b3261ac49317ae40640be88a9186a1dac3b88589035a3d3c3d6809303da0aa41e89156a2bf02d4613515d8b4a18ca8adc2af052541a60a19068a0930b5c16a9049010d1e563ca8658933f00c44cf51598fd20ff28abc287059943be01d90eea2ab0fa419d515389260fa416b82d5008a10b425c91518eae203a44fc039113d453e09080e0943710e450d470f8e1e03828a6c0492129452e246842b21a106260db854d0312059a20bc5d5082e15ea7e0c4931e9e3f027fbcff700f945262d28f58896b202425a5147893e10728a2c4a508f5450e2138f60a2830aa445e513f81ce00aa89ec0431ea544ee281844118ed44e602d9010a1f7123c87d5137808a3f2a89aca23078a3fb2490c3f1124144ce25184c6a01b05c4806513188962452897c0491f6d44b602d8834a257124433284b892d711242e4896aa253142c20d4f3d807a3cf2893c595201144962e08406a247120c21a91218b82100a7abc4831ead43ee2c484b6a0df10a48374ff187d23fc27e8c5030a653b4e24d808e9c8700d40444a2b835a3f42330c1fb214d196e330846d0cb5285e2438088941f031c0b2486387de017c51546578a0a15ea1d2c7230f6a0f041d246538ca6195c23d46a78d4e0dd443149a782ee35d24c2c08300fe25fe4ad897e8263157409849418d7a03b47fa48d181d243ea439c2510c8220ca431c23705cd074619f81d08043218c439401f804203fc1658021003e285c4d38743141d0e4629380f2804311e42338633010601fc010800f224644841238243224a360c721829b1da60bcc70a817711a20b1c1c88941051a2612892c07f053e35e2891c2970532360a890c07f1d7a0a7c6a0511f80ca09ba88ec6990da5446e1268268a2331a8c32351178686445635b8cd6a2270a646955111853e393a887c021001e267a886cd8305323502885c6e10f950f2e1e58722a213124c103c207010d193624e864ca20f01144ba806a84770d1435d823b0601441615482cca20716941975101887a0a223c1c04b009a1e0a87fc3bf07cd43f61a482fe9f47125c7d150fb810601fc0ce482d8f0220b287cc2730bce1e2a176c06503c22bfa140c2ed050208fa84ec49b21390bee1a382faa1d7016c40690eb1056116c3244a37894a28da326c64d0121405e80b8806a07f40fc25a50f78096069c0474d0f9a1e01a2761cd5705363b0a4a6c00d129919363bf882b0c9943d624f843f00aa107a879c493008a12e481d806aa1e310ac42e903b135543be179823ea1db016c14445cd8c2642f22ddc5cd0b761a52875c4a9101a201c41587fd0ad6159c0d084f3013a108c15485d50c9d43a624784baa1cf0abc8484eef8922123c7774e55891a395282cc46320b143960198408a1c70b4c1db87d48bb7166c2ed50e1835a42620d5c1ab135d437e2488665097524d6041855106c624d286ec49721ad26de3b787670ed61fc4024849500d226dc209496b88fa25aa86dc491097143662e184871eb13e8e0278f4f0fe23e8c0484a2f885a0fea307c59b0c1e28bc41950d78fe23d3c027906f011e43562799074a1a701147cc906aa1a3012420a50cf8b8618c2866c47d08661012865c0cd09b520d61f78435106943262648086a18f016c862c3ef1069430e21b896a860f10dc7c74131821220ba094c131060e04a27d6c05f1f593f3602e8fcca18312142024351879a05b203cc07906a2052a85fc1c302d942f63898648881700e420550bb808a124c0a3c14700d142c621d90b0a17301242148068a16f09f412050b584d242ce63286d4a163140c29850af8996138a40cc819010d1dde0228493135e1ddc84a50ad82e6021a855c05b0952107263bc4a718ed42a61658608a14f0d341f34935926a05aa852c42d096d13861a684e107cd) (q (ReplayFast.packedGroup 6 0x13220a7cfb90926427c047811d0b0a21a2046c08d029d2fce2fc8630851f0a5c6c9414f87fa48ec0a78235051e201614b8ea6851f1b5c2498297222d053e36b829f052e3aac249814e83f337248388dca82a70a7c91e414f97ee2fcc8fe8ca8811b021405c83e30322053c91d8297194a021c3b688090ede1d9c3b58f4f1f72023408e81a1042e161484f8ea6829f021405c923f24760a5c14f923d0b4a18c482c83e30322053c0638a2302d606840fc839301ee13741fd87e90fde3d3c3b48ca5011b0114046806b055245820a7ceb5194a08d471085a507d23acc7538bef0926053c8fe82610dae0b341fd82a9117a1dec7a787670fea201c85285871f6646d4751414f808a01ac3b49099029e054c1478804a47f48ec14b8eb5247e24a4652523f9e9e201c8388ea6a47b0a5c758523b852e369288bcca517de47f2838c66721b52b5624e8543035e41c20a7c045213201ac0a79116959f2b5456b8737159d48e60d6901ca46f11543015235838a216a8ddc5d5237548ce82e90a1203a287c1288833113a04c2918c3c10cbd48be1fe83fb0b4a13747c4522580aa469a15bc2b7244948b60c68a22a4571b2c3638606a4530b6416e823ea44f43bc00d91e0a44b0aec1965223879a15e2910ca1f0c82417290fc17d18f948760c08cb49fd33ccc7f4521b820a206a90cc17d1be1475616c91d4a3cb430417990ef0b4a00941fe907f0fde04743b48fb8a35310f4263428185020cb2070c9af03c2427a036c17d024222a4197876f0b4a1d9c3c4806d23ca0382177c2f705de46a2387c17d02423eec45480010e1d485e0f592159272021a8d4c32d0e3603248d4519180b24642909c085017148461e0834f07cd483e86086d71f3d474e2498809100e202c3b68f4f0ece021c4d781d91f713bee33491d299b3483c77d842919b1483e213842d199d2d8660b842916c142d619f90b4836f06dc42645c78bc640442538c771f66181c28085c70db624f43ca8fcca41b198c789445d8a8611747d2520b80aa1082904c94d1ea5481e0dd857aa40b1a2c3834d0f808a343a901c6c90cb546568ca912aa4030e4c0b550d38dae201c40583fd1e9e1d9c86951ff804a004c07d51fd8eca1de483551a3a34621028fdc2d905b60e7a7d9c4411f6507561e481d485631274022876b0ede3d3c3b3808f01220ac403451f99f9a43128fbc71123dd47d6827816ca00b401425c51f38b8e1adc120502b89ba40aa8f8c6090c0e16742e948698342085a158c10307720ac443451ef8baa19428f6c05b083947ae36086c30c91461e1799186a3d345dc61051e782ee021a8bdc54d22f5479613091e385c209028f0c14110e1477e3108720904b0eec1c7882486cb04ac1b2878e935710a44d55097a12e01a248dc03b123520de2cd86a50b6316c44a88836a3b719dc45150c982e643248ed51dd87e6088c01551db82e63f928ecc6b30ba5472624891c8a3af177c30351d586860cb28e9c58d0979474636d8538a39f12648a851cd8db6181a8e5c4ef05f203e28e4c60d0c9512d651984b4a38f064417980f6a36b01248da806aa38b150c519486b895221aa8e1c6db065946d68338415229a04148da51c18d8e14e22b1c5630f9d46fe30684950f9d46f61e08722a14701a4035811d04c2428a064c4e9019146ee154865aa37313fc34a436b8de60daa8dbc17506b60572064c0c91f9146d6417889d10b146ce8718822a36344ec77f51af8f7a1a528d6c7170ded46ae07d8025048d425e06a874e9fdf062c7f74f378952425a418cf371066079c41848718062115443846d398ca1b4a783c491091a3c1a13fc27f04e20cb28d4c93d0cbd469e22a8f78a34b06340b551a3904220ba8d0c58d0b1235fa7fbc4551fed04d609a80c5023505860888160a33f045c0e7518f806209fc8c7519d804a08fa8bbc4a922ed1d860b88760a33710a477a5199885233428cbc2c10392212a8cad079100d09261398248a32710b42138cc68197032c0b651918bca1e2a8c7c2f1047d46360d285430ad1462e2a1845d20191d463ec8750a313031c0c580f4a30f031c0c6907e96c715345b14161878a05840e75185830207b2182c6190609460e1ea81ec8eb71d6c8c1817d1c3d460e3ad8ddc9fcf08f47f34f9180223e4213cc27905e209028c0d11d02d603347d44979810a256c4bc517f830239c28bec19f16c6066a8bdc1c3109600640b6517988c611d431a51778d961b3402d8422a2eb05bc0c0817d12f23b2c4888df6a2e7395c0c18de89d2f0a5c14d8e96a2e312442478f20a2df0a5c5fc475588be1d528b6c49520cd459e14d8cb48a8f031c2a38a22a2cb45a487d515b891e45462a187ce81c304847db800101c105762a181a502b9447616f82db02d543a62c4858d1e4542262139088a1c31c442b5506d818e063401d82f301f5413e2a88f8c989316248744845908a12f2264c13f20fd08d62648235173d2fee375890497cf41b40434bbb802a00a411f4b63818e05b25a9c3bb1049284e35d8cd68b7f1b3408b832c87b71b2c827430d8cce43c211ac23517f50c2e1a190fe846b08d48b285c304fa18c4120839905990c162f189f0846b0dbc05180a521c20ae415e809905920b1c2df82290b864164318824114260bcc1ce839302d208d4624875b177508d6182830d06160b4c5448a8f14ba) (ReplayFast.packedGroup 6 0x2ecc17f414f861208740fc808501720f8c06b8297194a09f42e190cf04823e444a682cd20b20e741c982a902d632140bb80bd1f56021c66d876b1e9e3d4c50f8cc681af0fa40228fbf02de053c06b41f99b8607e45dcc29b1b5907e663883e91772021c19d832f0ed61dbc3b687f10ece20246e581f91b0e123c2468ca91b89361e83884b70b0e37148da8ca9a27636f25dcc16f02ee364414b830f1b492ece1668671862e36aa184cd87043a02341848e0318fa08d42498bb31bd232a472243098612380a187c27d1d710c267d98c7d07c6124c11a829f1f7e05bc0a791fb07fa0fec2d286a509ba18c438287030612427c5da8e0f20e2161c14b8e0d1c1237c43de827d17710c264058eab0ece19c4184830f052e1ffc8414fbf8926441c04382610ed60b347a791409f670a6c6fb4eb98b86433c1208f9120b24802755d0d31011361e0468d8891070a5c6c3421d843a02d414f88831e1d301614d8ec89107023410e8c0511060a2c14f83e91cfa05f4454833b065e1dac3b68f4f0fe2202484f887521f6474c78f90191dfd2ee634a8f911f91220e058821d853e3374046821d180a011414f828b1f7639f2145c29f1c15035e1fd80db01ae3ee41459090843b02dc0468c05053e33747878045053e0fa42498883065e0cec0439107209208743b68233177247f2441c29f11060f8c72dce0b03063b32441c16f09260fa4022814f07f6220c7054dcf865e0cec10ec0870ede1d9c3b586a5008a441c7dc90970466049410e488381b6035c7dc888305171d94145800a829f01143f487ef0fda3d3c3b4880b029d36c630185230c0136be24f91a89b570c541614187818e061c0b54c89888232226cac6310e0a3e9a6c7c451196f12842c79008991316447e84c6d834a363a5fbc2b70cb92e762488dce93ab16944ea4b9b850e4892460cf4f0fe2474a264c29f19b90ac64368c888323163c24f88c0811b0a6c04680b5196e023423f82b103222fdc264832f010e16943b58f590c6218cc7a7861d173609f48f9870a97373a5c4948c9c89932fdc23f83e918da2e745cd833b065e021c26e85a50ed63d6431886330fe236c4264861b0c3a09f47c891f30d2a1e4c279916d0a0236aa5fbc47f03ae05bc5fb827d0b86433c70c8f911e8e41641ed91f308f211cc4bc9135230132de158829f1d99122e24d8d0e85630ac405a808c8563064404682b104c209f413b8285091632dc600847f2106441c3b2876302de05cc36b8f4f07fa0fec2d284dd1eb2416431887052482031c88e91a514460d7c0d085bf135e1e4c24e8c46996f09f491d448b9b5e0ac61588e951d5630040c88e95011a11fc022848b065e021c88385a50ed608cc1ed8f590c623d3c494916f0e0a3f2c7d380c91d71122e0228e9502de05cc2289241018e2f442d283fd0fd21fbc7a787691f963ee40ec89af091640242c78bd3852e3aba5e8c451245611fc7a390590c621824804911d0e0a144c28f879285630a7c602815321821694197816f23ca3372147c1731c79064604680b503220ac4147827d1b410ac60c8808d053e0a3c6468d951cb22f445e9847f196e05bc1979107010e169411982b11eb2396a65bc08d053e064472c847f1b2a2f4c5e88da10452170c7ac8e5b093a0abc44191fd023a1b5c917428f816e02320c8c08d016a02340c8827d051d06460c88e95051f02dc88b4191851e0a7c65b816f03223264883832f04c2169411990c11c9d32de65b8daf84fa054a65bc28f053e02dc64c91e51f650a3e14f8cb71b5e09f41474793a0b21e4a6d7ce95051f02dc1474cb7816e3672046c08d1b5e441414f90d71d923b347df816f196d3efe91380870ede1db43f688091f7e43ec7128ecb1f8e4582913c1d712f23efc3f487ed1e9e202c87d909f1d96077480e9161a0323b1a7dfc0c707fa169482c86311f7e288a86bc287005e0fa491390d702de0cec19784dd0b4a18c41ce814122c203e2922c493213e024c2c681a31c81435e1438e9521ae20128b0c019234d435e2499161065e021c2d2876b0eda3d1c82c8809213e43a42c2858d21ae490e80c8f02a2c3124c1438e95005e05cc92092430fd21fb47a7880b213e07748b0808ea487031c1fe83fb0b4a137482c863102d60e4c07d5241852e388291fc58d1e4d489e143829f244e0cbc2d290c12479489e14f81731c7a0a5c7588141230d4416882808ca3a748849195105a20a02c472b5105850e44140588e95222d458602191a6a22f0a5c7255105850e489c0589057853e3ece14b8e4e9b5f023414f82871f6636bc26490258b8625348f04fb3850e3014755d23b1d2b170c8604845908a0ff2722c32f010e441c3b6823323f932de043876d1012415c84f4ca98926474c5ff90a4980b0a7c6e34c038b1a3382600c29719492ffe0ee81e51a1d04f682c854f0b5d04ce4048233204902360468085195202e46d68cb504fa3b240998493027a2ffc0b780870ed63d3c45e82a904120b325ffc23504523b2491784930dae2ffc8fe413d823a083c88290908267124c01d827d245208a414f8c05180632dc60091fd0eda1b5c04383fd02de169491782431f2204740998221212204f415483df0599368614b8e44995302345fb4c9d852e32725fbc2971d2521a614b8e9489930a5c6d0408d811a0bcc13e803b047e009404280b90322))))) (q (q (q (ReplayFast.packedGroup 6 0x8be48682cc826708bc0998d68861b15fc2858582826708bc8c08133045e47947384133845e46041178e03061a05f40908cc3045e04cc454876f0f1233ec2e48ee099f71094770827d007e102426e91e301c9330e1178e0320720c36738822f845e0c3464e4ca38a8213e2186c22f061a328c6828049084e492c7db4ca39a4e08be18680a10266328c63e8495235605f411789c89947109c14f804919463eec72a876d0dae021c1fe816f02e61694705827d1f2209048679059121a0b3404c81671bb9328e6f48ca31012202c3b686d70ece021c51780db2299328e2138da098f303347e4430d861a31e464ec0a118c131e663c830d248d31e61868d2698b3202c42e430d82660c3462c80a118fa12540508cc311513166215903918b210ac81c828a98b309f42e1824107b60b6479a8df8861b46ac1868c57853e39f25e5c5c9089618225d6c5d524a10c36099827d0b86433c1208f9107b6416416c890d059a026479a8de51cce199c432816f02ee059c70d413381422eb4099830d1bde3924651922f1a6d0c3624a80a1084e0c3462c8cfd1a3a01247db87671016490c6a0430d8142445c1868bcb18f10c369178df08267480462b8297175a02846308427193a34348388133061932760248121140e322e119830d1af131ee02484271012201c40586d70fe21d9c1fe914b00d616942ea82610c01315e14b8bad084e086c0508c57009233ec1f58d2f20e22024403880b0dae1d9c84b8a2e979712540be89c90cce3382117c66701423382083c42707d6012481c8e550dae38c451783fd0ec61d9c2d6822f0fe2202c3a7916d21f6041c40d4bad98f6327475380a1175a12546458c5918f205f4043876d1012490c6564bad885601245d68cfd1a3a04849268068975b10ac5e59039175a2eac79a829f1be92f2e5e78bcb22223cd679a8c8e993b3274922924f052e349a928c44b0c05493e14b924788560124923924d8856492e3b3880b249312f46bc52479f6e3412922c2971ad1417e163809c9a670694806854320bd327663d9181235634cc0508c61092a028490f80870eda20249218c9d0906170464784e716e62dc46ca4c9d81423272890c5890c7934ce0508c6101420a9466e4cc38eda20249218ce09977120c2e08c8f09ce3652647c4830896448263dc0a118f6327c74d8ded1c8e49046994c7b98f60124900842b052e33fc690812100d21d9c4058d5b097b163433384bc98f712540508cbb191e31ec62d88a90eda202466192438b1a199c25d5241885640e2917c4292071489e6ad87131aa9480604f91fd900a35a28f2c4292072380a8eec1c316c546d606391a4a357028464a51a981423292003c007052546060508cd0a2c30cfc134463d8a8606940b984992192021c004876b0eda1ff48ad88090ad618f462451478b1a12ea8a0c299053e34ca778c8a90eda202425d8c490b1a3bc289ac29b052e3a3a887c7110af1441e3348d84a20b199c3328d82a1af00c491450d3852a351282fc79b104e15aa825c6671af11f4e33387d2a09305cc71f50318d9a14d20bdcdf702f637727e8c29717e93efe0b992409f6705f40c08df69d73284c88a86309d570a5c5f648e5853e2392752c58b1e19271e34189c690d30a7c4344e599b3606046d64bd585362f52115c2f30455391664a8173190908ae01d822a9bd701147db4dcfa18a07147e64daba05a05aa434c29b10d121d61208f91240110fe14d8e5886133b340c08e7c84570ff41fd85a509ba46aa10ec38d02d9035e02a843f228d023606b80b501ae08740468309045621d26d0d0711d0121d61438da110ea39c40be88a9065e1dac2d287f10c6211543018f130baa417477a8ffb20323c442cb8f0d10fe162c3898b2490eb0fa46d5817d11520cbc19d876b0eda3d3c3f88809213e21d48e9858d248643a26d5c28717b22f6c88b85c3221e433c0188241133e3e444a68f4723ba243411082cd08aa3fdc15d888a9b43380c1438d870b86433c1208f9120b2243416682a91f660e741c9816b0eb6021c3b5876d1e9e20249228de89b0f0a5c6f84bd1a0323a92441c29b1b410c2606b808d016236241848d9b1b861db440490fb1b8a40646e58dbd0eaf1634387c48d20bd0c264548d9a845702c406b41f984aa096419640d781ae08740fc830904561c3c2e18c008e1f11fc5b49167052e41643188f590c661c146528cdf04fa090424e82af016e0e741c98c95230222a4642876b034640c2115c21d053e0fa40228fbb1b561c3c2d285c307fa1fbc3b490831f72034c3ab822b016e392a387c0451f760874046829f1b561c3c05b8dce8e1f05bc05b91170eb609f47c88bd08613023463e81f9043a035c04683090b4a170c19780b7052e48646f04309843a11fc04686311eb20a5c387830904fa47cc6c3470f88fe18cc7ac863120b21c1405b8df104fa09041ed839d072646043ad80870ed63d3c4948e0c86130a6c6f541f9843a035c0468c7103f216942e1832f110605f405b8d9a83f3362414b8da504fa090405b82e10e1e366a0a7d13b19bd035e06b8c0501ae087418481f9053e33446d5816f02ee38d4187880481af0c2410e81f9010a053c06b80b89b9f01146d58fbb22e5327614d8c9c81af08740469167053e035c6d58183052e3a4c13e85c32096433a6d5c3e91b9d361e13e8241121a) (ReplayFast.packedGroup 6 0x41c60e4009863a0c842aa81cf01422f0c0048b55112e05cc2a181a50b12123c05082bd095e228c5af83eb017e197c388856b104e1e6c3e8829102b902fe30c829f16d900265c18543034a1624247863d219205cc00480c1017e021c3b587710eda3d343fe91510f5a20240ae918d0ad61b8c0f690fb18920eb439b8715085621e43d384fa912f16245b7863d16a91c962588b7d171e041c8a58b930baa158e15e84af0c321972189c3130ac6027c5c145638b12123c16d82d905be12dc404880f0eda1ebc4548087176205bc0c08a0f17fa06848fd83d103de0a5c08e907f17d90c4e0508b650b12123c2aa808109621a3418e831306421094215842d183a30341f790ab00b643b446a8725188a00f401c816102962ec45c18c3d024222a40be8c8f0ed61dc428587ad0c26292c44b856303d526de16e82df07de28ea017c3ef05ba0b7c0178a3a8fc715340b6477384fa170c867839d048118b613e85c3219e090430491f305b21b6c34a870305fd0586099816117a9175e0b98e2e8b8b0a947514545862e0c8c1f3443f82e61dca0b0c05b1ea6175c21f8545136e468402d84a9086e107c2ea91ed07de020401e88d522ee1994248860d21be202440687e31056472432482a90e22228c08b85e70bc200f4332860d1ffe13b479e850108c611942d285c50bde18b434a86f90dee0b340b083c523aa073c0af80fa936f016c7a9805b095210dc20f85e71e7a17242f589b721d2437c404876d010e0a940b98e20936f12a48f6850709da0fbc040805b007a23548bb80c704f2050c476853b02de16144db454580b63d4c14f80a118c2175c21f829f0a8a3272435c00520f115166a98b8310121b5c06883e9085a28bc1fe84dd0b4e16a42a28d17095211048f6850700b621ac2f3917704f2050c254844123da141c02d886b0bce45dc13c86db0b2e14ea2a2c4910cca1834406882b23d6201c8ad90791712151264ec665189244ac2168d54936f26cc86f47739e9a473c0048fe486c7031c1b191a48baf175c09987731abe37f424888a90eda20249218f028baf016c4db88350bae1dcc4db805b095219942488435083e175414f8d070b12312487587131a19175e02d89b7106a26dc3b98c9d00b612a433284910c1a10dc20f85d52342437c406882b0bad327602d88a90eda202486f883521d11dce0508cd11c061dcc6b44c638d761a523b9c77302663bd23b9c9b70ee6126402d88351e191dce02d84a9136e10dc20f85d511521dc43d68773105605f4090860d241a192432582a9114606840f581e90e723c4a629c3cd114526de21f8133136e0284631829f18a5318e24880a118c63174454876d1012490c6674c63993a33fc050805b0cca124430684b9101a20ac435900f0baa318c85e8c6699ff02843328491084a403c6318589189202848078c6300b612a420f85d521d61c4c6334c9d8cca124405088a90eda20246249243201e33924dbc43f026626dc5eac29f1abd26de44189b7053e33fa4dbc665092218344db8bd509722034415849100b621ac80785d5244e19225eac05b09521244212841f0baa403c6aa85891892489c87549b78cca12448078ef0910710b4332849109722034415829f0c1a016c435900f0baa175e6b98649092b1c4c6bc443f853e35a213cc677065a0ae404e4133813e041c099849504f2349c73e8de5222d09e624a81070266103431d85d711062f5401d827d245210fc2e190cf20b2090c13c91f3044608842f486030c021c2c291852f0dd641448be86770335175e0838d26892b041c19dc29f1a4d041e04f8133020e0cec0508c01020e327219dc0a1193a0a7c66e8de522cd041e04f8133020e25d419d8d49020e04cc24a85d702a51256276844b1e7a17248b6849510121db404382a5061112562158495225612dc1848585136e021a8b6ce93054e3ac26a4c107026625d409981071a92175c70d5111853234e27ddc5c91e79352679e85c91a720a6414a8d489e7b00f4276844b0811041e09981071e7a354c7dd8de521470a5c74e4fbb820e354c7a0c29b1d813cf66458d529d2b05cc7134c8b853e3ba23e9c03b04fa0bcc3e94911884a3f7a19dc133020e0cec488920092eb120c7a0491192220a6c6f28ec892233544472c5cf09063cf219dc10702660cec48888e51ad124462eb8ee08fa703ec01290ee8baf09f42e490c086773b2414d8d68820f027c19d8429026618ec2eb89751916041c72a876d010e05bc7df89111d5e0e942cb90e90fa63ad2645c4291a72322c1fe87ed101638c68388d789c3734e46f7c2991ae925d66f28975085237ba4bac4290092395436b89749bdf35d4895827d241e20222ebc33b026648042eb8de584fa3a524bac2f307fa0fec11585a509ba05bc4ba90a28baf35a414f8f0e8677027c19d91fd0a8e041c14d8e928a8f351c14a8d388677184c2148133092a0fac19d85d7053e395414d876d0fa23b34043853d219e05bc2a389788baf10342d88d47007618ec13e90cf0b8641648f982790486088c11085e90c0618046bc870b0a5e148c294858d0cce0f543759051160e43fc8be45b19a8e0a746ba433b845210a409980d1092a0fac7648d69053e45fc19d8087065e1dac35287f121a245b42eb85b09b43199c7454cfb8092217481d8fb6998712f4793478989ba30d2099c09f0265)) (q (ReplayFast.packedGroup 6 0x2ede0418fec975712648754ba98dda11ea4b7c4a112dd2e9e0228b9b855e424a5cccf4f0fe248ca5cbc1a31437124c0229045214903f632f86590552175407e4799a01a16240b881210f3123c633291c88a1f0fac8df44398872015414185c911e2286c872845f0a1d2e4e08e8870971f00e41674b8b8cca10b41579046971312e481d8fb896fb18847f54b778ece1fb470e908296e301ac2ea826124a1051e246842b028d2dbe32c879512c12db6236862e96d710a47d14b5f8512178c47c805d058e473415b4849807a21225aec44922652d6e21e913285fb0bf48504b5988c6117c84590d52141249635989250ba52d3e5a68b49162f2d345a74b13962e2d245a68b12962f1cbc39b8729162d2d3e3a18b4e969b1d243998b4c96271cbc3938b12969b1cfc5a647758eea0ffa424c44709da2602324c56d109219221b1c55106c52d5e0be8949115114d6284853496ab028c0994b518a9a020c1f7914494ff3d241494a798b22437253bc1a320390bae19980dd05d50dfe55c8ab50e622aa21bec37f06fa29dc1b88a7886fb0df41ba8a7e947f28fc5a88b090e6e2d125a8c7350e9a2c6251fc7490e8e1cbc5864a3b80760bcc12345a38c36168a4e6c0451da526de0028c08930f27348a5491187820eec37b4879853e00ca0adc79b02b500ce01988791819225e050808c90f31f8c00280b116ca209e216881981460232409c0ab00091f8e00280ab17051e76216916921491c9613e85c304811c5622085e30c0d137e26f8830859f120c16746e388963e3a019c033187a120c2e0879c859f17047b240338dc62e841678715006600fc7e84033890600cc2e08f58806700fc019800505b60b641f1839f02de021c14b916f0ed63dec5ac42cf859e1c5601c8b82859f1c54371803d007e0b3c14b8b9916a22eac5ef84930306021c3b5876d1e9e22f41578bf90e4a10ac4f04725807e00343f38be48e2b00fc019803916aa2d641508b5a8dc7028c00246939e72181a348c4830b8218ba343c5c3130d01060c782dc805f10ac67d400988563eda002c00917b200bc0028ba0805b13b461a4005805a00140d1817322122d940208687053e2fd2343c2a51fa118b6213808c800b2f0c002802d05ba05bc348876b1e9e2d94022862d2211001601680050ed61a1c16e869182de021a343cbc7054a01045de40059e9e124c002862d011d00167a786e3187a0014249831d06420b6c16f8bc32032074c0b6853d137500b63438b830d221a4c7a7807f005a26dc371cc1d009e18b480e46938d223d3c343849316ca011431689ae8d232e0c34387630f0a1a44189816f17862d940c5818f008a2ec45fe8fb7024210942168c0d186a245426e8bed05c60392348c0a717051a1e5c1868700fe068c24986911e9e400480e8b65183a00b44db46918ec61a440538b648d230114090900301c6425421284dd186a3032343cc3d014e2ec45b281a3092626bc7a788070d0e3bec6254687885a40846064305900e437a017cbd900120c140178b8302e62e840d1910916ca05cc7e380870ed621b461b9019183900be1828bd9001200bc5e181a105b60b7c0b6854d00eb2e840d68c36805f2e0c017807506272f0c16ec31d06420b6c16f8165205a447203ac8a90eda20243b887ad0ed63d3c0be80d109620c7c18e82dd05b60b7c0cb819f01060c4c0b6847108c6153434882c30d0e124c0478043005645e41cd82cd00ea02e2348c4b1063a410481390e90b2e07b45618ac50e6e312a189c8a90eda20243b58f4f063a0c840e98313174222a43b58f4f09264074047804320223072189c6870926024c80e8313055e308a343cba70922490c5d44313892644f4047402f86262ec40178911181900be2168b65084e00bc5cd8bbe805f109c041802f18390c4e189868716ca303451f8bb08d0f02345c14313896232ca182c00917b2029c189868716ca1a44182900317410c160538b650c4a04845d08493008a0c143168d0e8d231a4450b86931762062c5e146938d22285c16e82d9176206545d08bfd0926068c84c8261052a08fc5f64691806a2ec2343c313014e10b45b24313862610947da8c0c86273034189849309222e9c31ec6191bb10c4e0538b651742029c01c807f07da23540218487062626bc800862d9f96068416d82df17861f8c61b4313863e0c8401c807f07da235403080430ef61d9c7db8fff17610c1621683e9008a1de43bd86d70ece28bc1fe90952106137c06a812516ed03062208060817f10b4046404184f6435a004cbd90012027c0208c37225a02fc060842b183903060508b64817f02845b280bf07da020401e88d500862e0c01e82d905be13b407c80fb023a05bc7c340bf983a0c140508b5516ae2d7c0be848d103216345b84041813e002405080bf0082030460e8b65060b01241828b751f6e1d8c3b387f110161c9442e8669172d0c1681c8bb0818301b45ae842b180d01b62168dd4808302841f7808105ba0b7c02d802b008203047a98b6b18222edc0368b8a818302841f7808105ba0b7c02d802b00821a443498687084a403c31680c1189902fe04f8009017d0a4640990a4817f2e0c0ae80a116ca12c416d8c37187a47745e18173010e1dac3f88291201e02fa148c61913e217548a583051839057614f8b8281830a7c5c540098626027c00440bf988a) (ReplayFast.packedGroup 6 0xc8c1df83c1131e29442be8a9f014a17b432d8aa58b860a6c6948d7b02c235f254fc061087602e246bc179130a20c445a8141027e074428c852b01ce238446b80971599235e2d284250b92114405c80591f0e4754528857d171a0cbc60948b39166232454f869b1b5642d412788d6953f22dc4598a571191298e45a898502f20744418813f0a5e429c54583bd13930a3453848dd827e231e19190a6916b0d1c4e4820f029522c646388dd1162295c45a49c988aa07424c2c7eb040a03a40cc48e19f5e0bec07580888fd720c43f580e90cc2283a3f5c1d1068e1fac1a382ff0d6219ec486817903a220c410983df03f6081483187210a3229441bf8f2291b30884121417982f20c9c10790a682f30d1c16588d90d760bfc0738a13047a05e40b781d1106201ec22088e106462ac4044809f08c201847f348e183a20b2c1a388d914261aec17f85c900f6083c22085190a5620c416480e702de3ed42f685f7047a16940bc8425023a47547e8878b0112027c021845f08c62b3452c857b11c23b247658ec71cae301c6d648e192a623840ba8fa5192923867178e1f1c4e321471d8c7b21f523660e888d90a5e180246cc3db02f205bc0e88831068e36ac107807b0296114422080eb11b2022404f845f08c2119412e8f8700c2197c7a885a10bd12366073816f068e0b644bf80b9141e05ac33b847104b92346330809c8fd711540a544798a5607420bcc08300fe25fc09f808300fe05e46fb8e2502ee351a0e8c1d1041e261416482cb041e0744468846700fe11bc040883112820d1c46388b1116a11e488a8a63045202e42638a570a5a237223cc8d908f2119c3f5863513922382531c1411219297e12690b494af09348b0833f0d3642ca447cd2d0266348a443c6c7103b1b2c30246d1903a3b220e8c1d10d761ac485445b79e6618220e8c34705fe04fc1a382ff0282074220cc5c30c11074663290a7077a0f0419183270cc20d1c17f80e719ae08a4443883112820f4408e85b715623fb43048bcb03a2170c38684190b0a145452f8ed10da22aec5318abf14ae2a7c552833f0212159444746d186f62a2c5328a5d049a1b4252fca5f203e0dec72b8d47242a07c2816cec10df63ba280fcab715761cbc55f441999ae18242e1870d083202e4451837f19b23bb21bfc37f155a1d043948aae955b2aec3a38aac8833106424f84a313251066263846108c6119432f84189fdb20c444390a7068e0bfc193832307820ef463285b71562198466b851b0a5a29442be8fed0b863d1c4a69009013a02e27f6cf1f053e35ca4f6ccdb1dfa10a477345b7868e0bfc07380eb110e335c4a082d91f5e3ec422f846108c61194386865f0832146c7cd822313d9106666b82d90c12181c4c98f650b6e10647cd4a5f95122a2c3978a8e83a32a5452f8a67152e2a6c126872f03a131961a3827d19ad074654b8a5f03a231948b04fe584ba181a7e8c0b912fe01640b584711ec93ed605780a5156229644bf4fa5940e397a6a6c63522f23532566c3bf1599263e2be8a511d951fae3f5898f06f223823aec981080a117c231875c9f37136c37b86949f0f1b241e091d48da71cf47914267867e1b4c1334dab877a1b2c12d91d4959b29640e54ab1877e0f7c507897e82f70a746a1417982f634140bc8d1682f7060c0bd4aa7954e29741bd8a62954f0e241bc8acc954315f45288a8b06f63b2a067c2ff0cfe033a543ca8515161cc45474a599b560592529c95b15620dec543425d84ae0972511c34705b20fbc7e68f5084bb09747a84831877620c485346d1a2c21a6463286d0939318ac766483183f6081441883bb1392288c7b449c988d611c44e44a5194a2294c5508565155d294e2af855d154d29465298a510ab629627bdc0591ea10da6375836890630d1c1dd82ff0cf60d9a320c64110613d967f38a129ea303ac89f4789884a1e227a5c07f1845272623189c891d311fc4744f499e9e1f3c047853d20e9122e0d6848a9e7b3d447e54f3b8f2a409a07ec04f092e03f209cc13923a13bc6157864c9da7124c3f487ed1e9e1fc44058e43a03a42842ae84b69c3b167c0154dd58dda1c72088c7b5079a07340e98961022205aa698c39b0e19333633d86890ba532262078ccc9813065460449c99ed20d9c0638551176d178628184a5027e164406484411ea6322451b853909de178436d86951f9a152c90348c1a2aa0cbc4e4876d118234c26a4d01d20861c3a698c8090e1d341e24f843d224d21b60b9886c99ff41e4182486d90da1dac8564949834a05cc4a490ac99f73e947a5909c9983153442641b78b2215340db4c2380722df424284ab1845051e0248146993b4374626c4751f45312e25084c6918323043b54c2f88c6308e1f6901f1fd52df62328b7c983b0b044254c118aa2153c4fc4c09890e390a5a6c24d19811c06344868b0a120ca42f446ff8dfe19b43804ad9877e08040e948cd8e6e2d1a465c7330e6e2b62456c8cb115a15744664b4996262d245a68b1490d33b3443482991a61301e0278fcb1e9e201c21290fa97fb43ec8218fca97f33f2c8218c4897eb05f46fb4799834a1e62589c7111625041e0eb810684e709cc8c84bed8076472a5f2c3eb1f352f7e0638f3a85d71aa4175413580a204d25e3c33f211d2efe0869060977b00cc61749e1892e2782307c5a90c1d))) (q (q (ReplayFast.packedGroup 6 0x2a345478a83151618ac36f81d100421bf2037c52d00dd026e3348bf88133302444f85d280df026416c80710732007c35d86c700de03b407382f30a361e1409f83970a5e0e2c12a83bf116a19cc8ea80812156016404d8f51044a1b4c04b80c90d2a152c2bc8717013e13dc0998d77209239fa27bce6b0bae357a12cc2fb1aa50956038801f00de03b407382f30a36050409f839701d614bc12a845f04b2402450b875a84b301c403782f30216007c297807100de03ac07680e705e6146c1cb825508be1aec2f5841b05b20e640a084670d8e1e142d2811d113e12042e9859f1ea2010c12c8f0f19ba281c774425985e60a647538ca51d4610ac4184255872e0e6435d86c705b202246a6810b82a6386a04cc2d900e20e6400f86bb0d8e01bc07680e705e6146c3c28141027e0e5c075852f07160d1c27b80990f1636ac12c82550842119c08588c5115a10144f6478b872e0e6417986bb0d8e0b643c587eb0f56353426384a309421e8a3d5c45f08c6119423f857b0bd619743d1c3a514a23abc6b982a51e3d1e2e1cb82f30eb6302404485eb08be118c232857b0cba0e945288f1f1e1a1994790475b8eb602e212ac3bd04b209523c2c3ed07e611846a685d28eb71aec363839907ba0b2416585eb23aa016404e825f08be1d54112907a83d32a141468a6c813304741e88071072e01bc17980ed027e05040d0838b01ce22d4297851b215619cc3ad80991d4e3344738804903d21eac3b38069053210a47878c8f1dc10266038838b072e01bc07388b5013204741e8801f0b4a03ac179839901da04fc0a081a10a5e146c85586c70ce61d6c16c86bb09ee1e2c3c28a171fbe353409984650bd627c466f8d771dd610ac197478b8f1610ac3d0c29919491e2e3158a988f0b33742158a81051a299a3adce6b03d21ea43b68087013e357a339c07107160e5c03780e7014a22d227bc51b01a21b1c54a8a9d15522adc5448aa30d420b4c37086c5099642bc4088f7510ae04c42cc8a550da6025c2f585551566103c27b406f803e01c41a38be10476083c0a5806f0d8e0f7416491d50bd61e2a260c8e11aa510263ad8d171a0a05c4693435d9ede35a42168d52803f007c293801f01da2f5c038834707c60f740a5807704f6149440e91d484e304242ae81b50f461e843d387d909f219cc1134077806209c2039cf4f0f09007e038807301d613041ae8397071604741078077003e35d473e8089013e118c2408dc7236a3c3c4c78e3c803f01cc0a0807100e60bcc260835d1c3601c403982f301d60d741cb811d01121184240801f053220c200fc985003e102461589a6881301dc4c2801f085a2da44d34077930a007c03b807301d6102403884c1072e354c607808908c2269a4c2c07700e603ac204807105e613041ae8397071601e403f808908c2118c8da8985181e269e039807700e20f7416591d504ba180a4c2c0890902083c08e809f130a39f47878e3d1b8e263e0d18777028233724c2c20f023a16ac7258ea71c42369424981a3028232942168d0e80f335d46a985ab1a7101ce1a3820f029601cc03c494195fa0a345724079841e01e403b860891c337e40be8e5e918f382c0be8e7c851f0a3c73e44c180ee231c038834705b20f7426048dd9c16269c71e48c780e60d740388347041e052c179815280e71ac43638071068e0b641ee827500e6475203bc52f00e20f8c03b842500f6231a468c58d1d4d231e03883e3068e052c1ee82cb07b64754179835d023a20c414c8f2701fe180403882f306ba0e5c0a98d750112118412e4831994a3ac475a829f1a7202bc04f8ea71b4a19a43eb4077868e03ac03b814a8fd7120404447d789262e22369d1b506c63e32260c4c10c111a5e1ee91d48cf3272454545eda22634722d0c0a115b101ce03988d902820c02260cf430bfd09c613888d888bb126c22e44798fae165a1aec071073218c217dce951cbd0be673d8d7302e638ea113c3b706b900ae469801f005507ee0678c4a83a31a6c3508aba839f2b841468afa82f33b24657842b1d7d033e22f84630afd03062d084410bd101c606085ed08c2119c1a387eb019e01c47b281d10a5e146423284631062250416c820f059601ec260814b01723d4424386010d96095c2d082271f0e0be43868f9a818317b4038845f11a217b42308467068e1fac06780711eca074429782c51b56180204bc1fb077e073a038c1d1012e01c410783470296110446e8060812f05e44c281d10596030416485ed129a130410784650a3211e4231845f013e016404b8f870af629444c7865f1549030616581d100e214bc23c89850fd605e4418834705f6284c66b8ff9027e19e434b8259118e1b4c04f80c084b30ef412c91d4819f0d1c07380ce916b07ec56646d38cc2146409f90a70782263c5298aa7116a1b4c1bd8a84916b2aec539823314bd1b4e2be8a510da62a822f6c8b50bda3fe47f0898511c205e40e886610a56146409f90a707820dfc528857d131e35fc1508eba94c7407c39d87271571235e39e8ab691671cec55648b19b72023467c45ed8cc217b445a814103a214642958a630d9e08a44c288e10fd605e4418894104fa22cc2288441024e0b244588f5104423e1c528857d053634641ad8a871afd17b613e894d116a04fc8b188b5028204fc0e885190a562614470817911ae) (ReplayFast.packedGroup 6 0x27947f042e9873a241216fc3970615099e35890fc82331ac41a483008227046408940e981d20e5c3588ff4825b041426580dd09f62254096425d872a0ed212acdd510fe18d211ec0f501f20bcc0cd423b8926124467b423988520232112c42921a105760b1815d187a0b6439280af1d562e0a0aec225015e0572112cc2910260572109c0451f1501d603a8145816a042e058814480eb2d940b180b717b2042c0b180a5044a07a41098074844b05bc0b983128427058c224847d0b0a131c23783ed014a0c7c190849f00c2235401e82df05b60c7408581e903a611ac0b68c3717422ec467d8bc280eb01d40908849176101d603a921683d311240f1c47d12dd073e16d82df0a9a42fa0b1cc2910f2042a0a2c0051851042e3f1810b1705038e801878901c5042e0578c2881ff2c4c5a78b1a81db123c2c384bb05d215a2075c7e7001a10dc63b84650c42101420384d513f102662168045092618a425c90470fae43cc403824d067a3d3c04c8b4c81cf411c3eb90f1100e093419e8f4f04d2026604787b100e30ee4081864280a710b43eb4021808a281a00fc021003e01c40298347041e052c179806f852e3ad2010c01f05920b2c03883dd00a60d1c107814b05e6039c010806f072e0e2c1cc80ff013203ac12a8fbf222d026636586c90cb60dfc5ed8173178a2964052807ba2ee084a00fc07100a60d1c107814b05e6007c35d839700f61a1404c8b8681d747540298347041e052c073801f0d7601c41cb838b05b246d43698a5908e2167c7bd407b80e2007c0298347041e052c07580e705e603b401086bb072e0e6416c810b00f635e475a8a1705323c9a085c0af1a7237bc23f8755201214646a6407b80e2007c0298347041e052c07580e705e60b24010806f0d760e5c1c5839900f6042c39e87471281042e0388021041e014c1a3814b01d6039c179801f039e0e641c583970d7601bc03d82cb01fe0b242d283d1023a0b640a28163034222d404f8d2718c235a40f781e90f521b5c0859179236a32ec12c842d07f9073e1cb839908be1d54044810a82c701c41ee91d505920b2c0298347041e052c179802100de007c35d83970732058c28c81cf0192078c38f86890dda16647f241e385b21c5c49e892104ba19720e7c07107ba47540298347041e052c1cb83a5141618847af868b144614220b1c2f301ce03b435d82d90f0a09740b184750dde197438f416389b615ec1d2893d0cb905160a28b470e5e2cfa0a2c7270e762d0203dc2c905960f74107807b113e285c044809f013233348f8845f08c6119445a859d0a3219742bd871f028a2d0c59e8729168905160a28e4b053239f20a2c58d1d4901ee6938d690b1a073a029c145014e099c0b180b5014201c41ee807b068e0b2411e823b05e60894010806f003e0e5c1c5839904721aec16c840903c62e1c6ba8a59019a45e40298fa90ded099e0b180b500e20e2c16480211ad2349c6bc858d0cd22be41468ade82c702d4050807107ba0e2c11d8347059201ec11e82f3003e0894010806f072e058c0f1c2390d9210240f18a59019a009c133805303a615cc2bb86ed0aea11ec29884010b8612220b1c0a100e20f741c5823b068e0b2403d823d05e6007c11c82250d760e5c1cc82d908ce072c45a8163019a48ac02986f71f5219ca233c23909ca1024133c0cd02d2154491580538d760b648118052847b01c411d8225004201bc11e425f87e20fb4278423d859208a4031823c84ab095455588b31551095612a8abb0e822ad211ec39707160e6433c81e904be29cc34c823c84bf19e40f4825f051a1a6454642558e8e235a11ec397073229cc52d82550479097e1468a8d14ba093411ec73d04cd08ee00f834702822f82029c2d923aa014c12f421384262f6a010c2cb0041084e62381071841025e2a691b480430d1c109802108ce052c0538409012e15342d085d6812f0d1c03883970426119c00f8be1047a052c053802108120e641c585210b8614ac2c286bb0b4a0b640b4816b012e168406690190b1e08ec339c29f118d08ee11d86cb0b3a1a5437b8465127a10142608d771ad235e46ba8d5f0cc6109c42245d78a56007c35d8071072e0e2c16c81690a9e154411d86cb2045119e295922b00e20e2c1cb80e705b20e6400f86bb0a420bcc1ee851508ce22d404091d50f0a175a233c0eb0426148434b83ed080a1d7423386728d2f01c417980e70a4201bc00f86bb07320b648f886972456353234bc071073245e43aa821308ce118423f84790ce73e1c2ebc25d047516661f684610c6a174a272c165081108ee037860680430b2403883970042296c11d852b14cd08ee109852100e20e5c534806f14e20e64539869904762184400885310ce1edc42f8f75067e1afc1c58a650dc20b4c00f86bb06de0d1c12a885504d2018c114814b0a2a034453584cb10ae13942cc83f50852174c2fd8625149e1bf404b872714e909561cb824b049e29bc3658696804314840378071072e0e2c1cc802083a31ca455e402186de0f740e88021051a2a32010c021051a2a2a010c021051a2972010c021178d074655a8ab714c2074411d80218d32219c43087fb10020a34544873b0c56008437e866b0dba18ec38f423b867e1b5204bc3c1042615c42d08721012e0d8c0a54225803e050411d41d18d361a6459940219512)) (q (ReplayFast.packedGroup 6 0x18cc2e187a90ebe1f74214808d014a0a5c75647dd82ba11cc23086330b8618d43d487dd16e632b42eb82a11da1119e14f846707da00a400a8d5b0fce16942d58a031a811f9e1f684671ab61d7c3ee8c6708520ff43f787690ebe1f742338c6700920fb46ad84290f0a34bc3128029221a0a747688fb700d634343f1c26121dd1f761f78f03016a119c6bc83ed1dda3c4c3ecc427112d1f160c08ed08f573d3c3f8922084a7094c2f447a988ce35e23d1c78507de39bc2398469014204cc64d8e8d229617544f4446788ce02bc789478f9fe62672233c3ed1dda027c6e5878f014e027c3d183ef096233642498467199e1ea43f487ef0fda3d3c3b4880b135e3ee40f090a488cf1e3c053809f0f461ea41f784b119b2013c5fe847108d21fa43f787ed08ce3d3c3b4880b19ca407438781e122991ea63c780a707de12c466c847308c21ea23d1c3ef096233643c2847308c2366c3d187a9a2ba0ff23d1c78507de39bc23884691da6119c743478f87da3bb43d480a7013e1e3c1f784b119b211c4014801508d23c0c6e5804f17fa3c8c13e84670f451ea679382991d691e96146894e8f1f1e14745878f013e367a3c7c7850f520abc74683ed1cce1e3c1f78e6f08e600a400a84691f461fa47b087a51ca51ea63c283ef1cde0fb4733878f0052005450f82990ef2394c36b87a584fa1e8e7cf82428f1f1e141f683ef1cde109c73346ff88e611a437f407180e21ec413447858f0a02ac6bc47858d4e02dc1f78785011602c466c808c8f1b109c24b88c1010d1e163538085016e0fb41f780b101463364458464f88e61184327475f87de3c0a37fd08518a11a9e1f68eec8d3f1624336d0df0cc33f044034647855e4232320c6190946197a138c1771bf106161388185030205fc682457d87e63872270cf3d11510f163e490fe876f1b944c5438781ba1e8a173c6e507363802172cd2f053e3a2a138d1731a4d089e14f8e0683bb0a7c73a4185830a2fd46a34185a2e6347a098c0a516a9043e2b88596803f043c00f8a47069e061409885f90be62cb45938b29058a2b7443981dd10762cbc4408399071e2bb457b83330d4d077634f862904a2190411b81dc8263007c5238ad3067a0d3c0878131030a0b2456e8227165e07dc0eec1dd15d907de351823103ee0b9a113c33d07360e6454d8aed01b208c417281f78f8a446a0eec28d07162bda0c2c7a507cd04c60ee836f021e007c523834f0db243fc1f38ac10776076457b8a9b06f60dd45978aed121a04c40c241dd86de043c00f8a47069e43fc1f38ac1077a040c56e81dd15da099c7f080d1045209f4569833d049a04ac452826883bb0d3c1b7810f07ce0eec1ba8af6830b0dbc0cd870d0e16121c3738e191ff20dd4576413183163d748be410f8412043c098836f030a2d4c57b418586f22a6a098c10f003e291c0fe8ac104122a6c0eb8131030a2bb44868bfb15ee283c3c24185803e291c0eb8209153607f4560810306660364095878f110219b4172413182060e641c78aed15ee0ccc06c812b0f1a1e3c0fb8881044d043e00f8a4703fa2b040818215164a082454d81d7165e043c576838902620e2c57b83b702a2061413880db1642143458e413184122a6c5978389042a2c9476887411659043e19980d90d460e1c4494109872e2fa200fc20f0a5a2c940848aed01d2007c54d810d021e2b042be8b210aba077473d410982120b2c5698331078a0d3c29383e70a362c741b78b210d52191c4a887c682130b2c56983310a5a2c941de83bf07762b745608af7049a149c28d8109163a2c8409886c523650f1629380d10a5a2c9458e80df15360f141cd851b0cc2429c2708b2115820ef41dd82870d8a04240988add15ee2b4c411824d0662438a1e2cb2f078a0cc41658ad2878b0f14336c2cb04622b4a1e2cb2d0a5a2c943a08b1d0d520e1431586ff0ebe0b9a084c1030212291c28d8b2084bb057c1e2825c844f191c33682268f4b0ef41dd8add051a2bda0c2c18522151e7e7e6842289fb1b14188882109f909d66ee81771a2d015e02b809c826b13c409a8275234d06163ee879f03091e8e19991188f17037c06d8884886310c40bb8d2102e2344a3c4c88110c2416a3c2c1511c491d7632c825b0cbd173e24185cf0c651d6e1d7824d066e3f623aac6190cb11c1629d85330db246e237ec6cd23811b8617991ff14751b4e59e8b3f0e7e2c1a1e3c3c706d905de0bb817d1c3e1b4c0588c848dbf38b42148e328dab1b34365841a8da705f40bb8e1f0da602dc71a46d382ee05f470f86d30daa209c71346d5978a2f0c79a46d3810a034414f88dc8d3711fc319469786320c540e9468581be191a33cc1951f5d193e2eb86348bdb14b403e45d78e061c1449042ff8d6e0bfa2d0c0350316285a2cfc18f113d16762c58ad4836b0edc3e581b50f4a1f722ccc71313ea193c22d85d50ace13cc905458188fa100a2bbc54d02cd15ce25587e9189a119a2b4c055088a01f21dcc2af077114c682b85ec8a331f0c84e44e58b92112c2c0446fa13a06bc2a180bd02b7056c3bc4467884e1fa43f690dd1016161438740cd819a47d2200c4471f1d0ee6216804516ee1dec84943b588fe3d621d2c5851b5d0dfe89985e322510d1e02288071e9e2e6a190c3bb071e0f9a18fc3c112c10c4e1f390ff077605a2185c3490d62) (q (ReplayFast.packedGroup 6 0x1c34355839d112621dc39b8a110e6e0e744b6839d005200543558893048e22961f682371d3921de42f81790e1a0e7401480150d56224c12387070dca0fb44bb8877143a18a4458489387e60fb42e985f9177521de35581790e0e1b9451a485f805605e423388c310be237c43b87450e72238c473887d8d563df243bc02b1186119c43b88e30e86236a43bc8771176217c46f86b10056230c0bc84671efa239c43cc73711b521de467885f11be0fb400a83f1004e0b8443b887d01e621e447186ab09e222b243cc2e110be237c01588c302f2119c1f983ed07e21be4396902d11ce0e8c7c286af115921de42f852d11bd217e01588c308ce1d2446d4727945a28d43938a3090ab1b242388029003a11a4013857b0236270c1968f3310f505ee3988a2c805700ac0bd43778bd619720bdc85502f205ea015c0ab005506d650088db12da28d44c488fb11420ddc0a881030abe06d20bdc3ed02f521561f1802a8be31abc12f44318e82233a1dec51f01e90e3e1f68866805705e4015838f059611841f6801507de248c1de887912da21cc1188089032a3a6472380af014e3a6c64f802f1bd90ef623883ed0052009c1c5839702d6227c46d887321de10c21c7c02b02f20b244a382cb12460e3c1a183e707760a344c4438f87da21e44b682311d3e0a74747402b82f217c4386802b0be205e41f680af073222d2015c5f102f2119c23983ed08d226dc460908500561aac49086e50592197a015c5f108ce05e41f688c1077a21542388029002a0074013885f06de0e3c1cd8879113e05ac3f7892510ee224c45d88df005608dc45c487787da0964467485f82f21c342f8485587323d8a2f8c17908ce11c423083ed002a009c42a834310ee23041de83e707160e5c044816b0be21fac45282f3228214c471581731aad17c642a846702f20fb443b88c108c20d0c1de83e7072e0054044846908e6421416c846707da00a400e802705920b2c32e887b1fee17c42f591d50172090c04e8119021a03d428f87ef13fa24743f3823310bd21de42a834305b211cc238846100520074234802711aa1b1c358892108a223143af84c7014a0b2416583dd07160e5c296851302d61bdc0e688c7023621da46ac85502f2119c1f983ed0e7a0b2c262860911ae1aec1cb85d305e6229242ac17911aa215246bc3ed015e05ea46ac3ed015e22d643c8873a28221ca42ac46707da215433482991d3621e613e8bba90ab05e443c8854877b11cc23483bd246121e61f68029002a0a141f0823f1d9a0a5474f485582f20fb423388c110f211a423988550592080432f828d07820f9c1c6898d0e76264243cc85502f222d446a80af059621e246ac855116a0fb40148015015e0b2c11f9140918f46f4462c45112dd22d61a786c702f2119c239847107da26dc3f788b50b2e1b64490875f071a1bdc38b88c1918219a43318ee491833b8c3338ef2916b119c5048729141a0f041f3838d13060a34164893e91671184234852d0a5e131a458c2371d3d2156458885508ce1cf444288a49163227c23388b1002a009c45980fb0a4e1fac449873c9167227c23383ed114a10c447187410a5a233a458c89f08ce0fb400a802701e6229442a843111c622ec43e8741119e147c456c8c901ba37e242ac34f0d8e11cc238846108d24474189893510a9229644f846707da13043f5489f88c200540444897923a24fc4b181f7141107660a881d91c3d22562b887b491270fb44338885802a009c079852101f505ee761829f02f521e65dd83ed10e7355c14b8e9e90cf09c46a9485f87da0fbc74c8e9b0856327a42ac6d91241214e35a84f0908b25b44b8872f12ed20c6118823312cd209e4dc84670e7e26c42f58741135a269420785131341207639f85f713951e163c289d29027204c52087391411204e3a2872d1419200628e89de8f8b24fc14689828f47085439e434b92460d2c4d846a78d921b9449043278bf208fa100c94712961cec4a7417988ce11cc23083ed1c3205e41008c0d0c9d080623984610c6a0fb436386c917c6080418dc7a3146a28b439989b0840311841f680150736022414b8b7a82f3119c239847107da11a43e2817906360c9c36386c91816421460a8667146a28b438987310e66304c50089b1121608041f3417987da1f1423984611c3205e474d82951d9105e635384670f8a05e21b8c6e50f4505e60ae847308c238641f886330c6a16bc37586e502f220044c4837106ea26c47fc896c900311cc230863507e218cc2d786e508d2199c400865f0eaa17ac16487a2900311cc2308e1907da0a54750417988e611841f6846907de350c75f80a702f2049c04f89cb1b52199c07e8ec48ff70fb474e47ef9dc2163472f475f88e611c41a7891107cd1cfe3af8a31145a1cfc4d8473d8e7a2814504873b14011fae47188db0e76237a39ec73d14621d1c51c473d8e821cf451647e7938a274c3a089ca8fbb1b943d18a350e6628b23e2c0af07da1a9c6a947a38f461cdc3a48a3c8d4f11cc2308e190d4d1ea63d487370e8629023d4ca350e5a28c23d1c9bd0e5e26d23c2c065114d1d7e3af89b90e7626d23afc7490e8628e237fc74914091a9e1f6913488cf1a9c2338f2708e6118431985a50c6a1ea43af878502ba1f742588427065e0ff404687e902661fc437f87a30bae1f123eec47308c2) (ReplayFast.packedGroup 6 0xe2410246fb946a1d04506438988e6118431a86f70056119c01483ef064e1ac413e80b1016e27942fb87e707121bec66e872788523bfa1c4d1931d91081623984610c6a05741f183df0dee0d3c1ae847108d2009c7f0872710de0e2410281f502da1cac286857b10aa46f2395c015004e257a1c4c3e306ba11cc23086350dee3f84393886f07111c9e4bb838510d10e261c488688def119c3d188c087130e241bd88be877b085410488ce87530a344c6438b86860eec1c583e686bb0d7423387110e4e1cbc3948a3886bb1c44233835d0752147c1de83710dee25cc01585130a5214b44fb89d3114e0fdc1998a190bf217ac495812d14490dc628f82d906e11bde23387290752147c1de802b12da144c294852d13e6272c4508189066617e42f58923144204b6032840f02590ef64f3872913bd0ea61d487290e5628021d4ca310e6a28221b8c6c708e611c400a80270a5a1ac449086f707760e2c10680f504cd0d76137846713721ca44d8426f88ce09bc38887a8866f279c1fb8a1884df119c1e8873f06ba290423383f307e20dc42fc86ad0bd624ac7c28a250e8a0cdc12789910d86144c29682d3075a27dc45381050c861ec413785290f090dc61ae802b08ce28643a2852913a60fdc28f89e686bb119c3a2835d0a3e0dc21c9c105081e0b4c27e43718726119c3a1802b03120dc21c9c4670e860f441f983f10bf21ab42f5852d0f52277c49188a11442144c7c283370d86093c4f989890996041416983ad0622208427d840f10390e3e4eb8a1d07ee27aa1c0c7b7223d0dc629489ca86bb119c1e8873e83270fdc4fe418994220fdc4ef417988c205bc3fd847308d2099c36382d90d62248449a840902ee046401583ed003a0fbc29685290b2a21c46b4817901b627042168f6e82f30fb41f7835d1119037e3c5895d01b22242015c46707da00ac0c9818907020dc41c781790726037c6fc851f10bd037e233817901be064c1c783710e5a25cc1d488a5114d0ea60c48467070205e4015852d0725037e0c98189071e0dc401583ed12aa37e406c80df1112149c4ce4393902626f44dc872b13490e463ee89bd0e6a26c20bcc1890d560dc40c9816f005605e438687070dd60e7a1c7c3710312064c0b78015004e0e421b8c19302de05e4238846107da0054013838f072605ac386808906e2219a1d1c015004e14b41de438f88ce0e043d481890d8e0b6435889210702064c0b7802b02f2119c239846107da11a44de89b90e5626941c78ee9126a1bec76043818312064c0b7802b08ce11c41f983f1004e0ea41c089b907461ac47c2816b071e214e4d2874113610e8e0c4819302de005401383a307230e4407d43a380560ea41c08955137206240c9816f02f2119c1f983ed07e240b41d18f850d5e21dc4ce43a9831205e443e43818702064c0b7801510a6009c0c483a90a4e03ec1f6897310ee279a1d4c8ad0703064c1c0885302de00ac1f683a91d8122b60c9816f10a6005401380f3114e25cc452c0d91149214e0c4819302de119c23883f307e2009c3588f8502d60e3c3a2c8ad0e861d1450047fb9f5e04621c7c189032605bc2308015004e14b428f80f502323ebc1c747d3910a13c234ec7fb12c90626233818911691a16238802702d622540b341898fa60624342819302de118400a8089004e064c0b7847102f20e4c0b5838e8d0b05e40c9816f0e1a0dc623083ed002a22ea0c4c189032605bc00a802701f61ad4015817908ce1c1c44286e50ff60dc44d24189832600ac0bc83ed07e206244aa83350d3a1c341b7905b10c2220434288531339062623383ed07e21ccc429819302de05e423083ed002a1c34452885f031202242604189832605bc238802711aa05ac0c487b491ab05bc23083ed002a0224433485f93d6037c4bb43938d6e1bac1c987088fa7119c0c9802b136a217c0b7817908c20fb400a83f10e1a1f4c35a84f1110a22ee179808910e51f4e0bc870d032605bc239846107da005423488bb126a022443387d310e522ee4f18179032605bc00a80270e0e1adc4b880fb01be22961f68df890bf217c502487781be37e23eec7dd0e9a1cdc50643278052005419382468dff217c37f8a0090bf1d343a58a2c8ff71fec506873314091fee3a5873914791f7651a873914010dc639889bc8327217c015817908ce00a400a81930fba26e4386839d0ff608fc12386b30bf21c1c1b889b08ff700ac3ee89b902f21c341ce895507da249445289a88fbb05e41f6802b136218ac774419383261f740bc83ed1dd20a6474e47dd88ce1d143a186f9005600a400a827d0486207439f83ed003a0fbc2f58923140228842968513114221c44f980651971064e42f802b02f2119c014801510ee22ec386839d0326091c35987dd0e0d064e0bc83ed10e605e43868193032a063c1f683ef0ff60a6476d8e631c5637ec10d8cbf013e36da45dc8771175230639f84668ba70fcc1f68231046625cc50c86bb0ba522ee23388b580561cfa458c3f307da22d2456ca090e9a28c243bc877005200544568a030452119c1f983f10bf217ac356892b144a1ea45188337049e1b0c7c2874d04d2264450487b105a60eb429685130c86229c08289f6915b217c0bc83f307da22c445688b58d5a174a458c3ed1fc204640ca8872915b21dc50c88a512e521de42f817908ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182410082c50cbd05ee0bd8a3d06f628d21c4c2871ef10d0618d846684a7094c50683411205094e12988f70ab623ca129c55f0aca27ba100c60904a617fa0dcc1b904021824165826e80db01b45b04335866a10a42138cd4866b332c2168ef8840306e423984610dca0804319909a8403119c10081b9064206243a484f085cf0efc23342018d921b9426581b906420cd4100896712aa0fdc4ae82e70712119a173c6b50d921b9426583ed07e20b9c3e944cb87e60fc4265438992da1d1c4b14335837213c40ae838884031b940dc832102ba0e240c4878f0782119c3a381930ade0802170c4090bd9080610a82e10a6e429c1b782cb021e22e20dcc5d304020d74137801f14720cd40dc899105960dd430741b9803e0fcc1f886f11f0a1ed444a856f0d72155447f89f70372279a1aec73d08cd080600f897304de1b241ae86f113220fcc1f784670c4e3ce414682008c4f0b2c303460f937e24aa2f6c8c907ee234a086c10d0a710ece35986a6864317b44cc8321138a0ecc4e545ed8bda0b2449b88250c1d0c864e583210c56273c23387490c4d18ae31589d7003e171c4e9462b8642272c23387370c4f0b2c4cc4321864217b600f89d2864317b44e789cb08ce171c4eb8737133208541a782c9064224dc307c28d12f9171e35585c68bdb1b3c30489cb08ce007c39789d313ae174e35985c782ba1a9a278c4f113c515c66488427192513c64e783f71429132e16c86b70d2910c6363903087671d3423343ad87660eb44ca43bf8dfe26944da874713610bbe17787dd13490ea6239846107e60fc423482d904ce1a9c34a89350812239a1c8c0f309e105ee0bd87350e5e28120bdc17b14010e2e1cd847107760efc8be43898d6a1a9a1c3c42919a50e162398461121a3fe41d18e191a610dee397874714190dde4c4872f13290dc674b82951a7d0d761f983f105b2318a129c3f307de094a137c26f003e26e21a6c01f06ba29021a5c62b0c5228621a0c55d13f50cfe11485d28667075c8ba432788523952177c58507210b7e3568892857f1cdc58b42578b92430a0fac1f505bd030612b80c0856b128c8044273806a4622126c2bf04e5083602f90f8803f1be400f420585b20bba0fbd22b0b8d0766306860e82c348ac4c941298922490a088c1d702c1007e233801f0e7a07dc00f820502520d7423383270782144419986bf0e7627cc19f896d071608344c487eb0d0a0b4c29588a1068204140ec88fb15ce15c431d811101160af416582011246093415a433f866607dc233873b067e14ac450433f866607dc233835d003e0c9c39d820502520f041a583e706de1e2419f434b866607dc233873b040a0d341a188a112da416c4308881070a0cfe1c388008667119c00f8333040228b41ae8327040a11cc230833e86670b2410241f7803e07dc10283330596249a199c01f03ee28b4233835d064e0814239846104c20ccc100833f8c6a18ac19f83a907821bc41b6838d0d090cfe4378ecd06f62632199c3f307de1a4a0fbc20508ce0d7400f8327078204a413783f307de1a6439d89cb06660f9c1b7834b12460cfc0fb8693040107de0fb828d12da0e2c4c4434b85960812199c3f307de0d341a588a120ca093412782011e722882193ca3d0e7628d212fc67b09e1007e084851f040a0d3c363812906ba00ac00f875f07ce0c741e089210d5a14a41c7401f821214a400f410f9062247c11b8908803f042428f820506ba00ac0878371003e0e3c4f589770bf217ac289852d125e28a44fd88ab066204b2087c36f0212147c10286c700560f040ae864f0596043c44f820d05920c9c458825e821f081408482cb0d8e057432783c106de11cc2308469021e029416488c706ee147c0158029002a009c1218333041a046429680f48667005401482430861043e10281090596132c09482050212007423482c90172043c04e425f84be0ccc1fb893712260e244ac44cb802a00742f6443184be0ccc1fb89cb011a244c31382331a790cce4a1891f0712259a12fc91712760e244ae4109840a0b2c08485f108ce04a4102835d0df60d3c1e083e70d8e057432784cb0212149c357825f0d420fcc2348461098e0dbc00a802707de03cc0ca8327112614c430184311e722264199889684bf0fc41f986af1f0a11a423084c707de0e5c12f889f05e614c445886031e721f14218c3ed0e821634508880500f1042623384cb0fce04a4102834f06ba1bec36383c107ce057432780290d4622c42fc90ef064e1ab423883f307e2009c7c2810902d6227c204843111b51a8e015846703121d040c9c19313b5132e2978205069e148c094846706ba1bec1e083e70052005401384cb0d420e5c2fe85f701ea090c08c46a192c61d044b644cb85c204a4102834f08ce0d7437d86c707820f9c0ae864f06de005401380f90996276c44c8a0101ba382c31385f713f9132e351874113be22841c380dd0f8e205428b90af13e50e2619881f6870306bc70f4205918209bc015846713621d044d2851f0a2614b4294899d134222244cc83f7099604144d485f90bd6209c48789ad09f60cf41278381103d04a61378467040a214c105820504de1bdc28f899d0d42144c4d081d700560844461899d0996005401383ef111203d406d8dfd09c6205c2948797133210a40944205842a02ac1f186f7069e) (ReplayFast.packedGroup 6 0x4b62308015042a02240ae80e900da1094239812d02a2175c4428b870812440c3194151842a0a3423080150112119c00e8469059221140a8809d13b105461b48461002a02241f783c50142049c4ad8375117d04b623382150b0a03a4036842508e611841f98015003a11a41f7808905960b245dd865f0326043c09680a1013a14a430085e9062e43fc1b781b51d4d04b61f7817881d301b421284610052005400e846907de1b2437284cb01d204b42c28f4502a20854698815d01121a141d9824705960b24087809d02f3023469b8d3519d6344468e81a31a910546074815106de1c320a8c12d0dca1b24265818902a21a140bc4151831203a4372812d21363d1436484cb00da11c4013839502da0544100418988ce03a437286c909961c247668ec90d660edc0c44201802a009c10581970a5603e20a8c12d08ce01b42888f450b0a03a436486e5099610942308015003a009c044820b0b2e3df422a86d90a561a04359811b216e054438d81b51d4e3c3c2d58a1514221d244d441b587de062478384b719ba31ec77f41898cd22844516896d0b5622e20a8c6c91e661c7c1668357056d04b6036812d0bfa0b2c173412d81d21b94096815108ce0dbc36486e5099603a45dd8193021e118400a83bf073602241f1853111a206220c9c3f307da47620c4c963123a26fc5024179878e0e7a0a8c0e90e1904b6355870681d311cc230815d076618ca06fc45500db06240b086ab0d8e057449086eb0402064c296802707de0c84036801502c2147c07a80e90b220e1c10a81ff08e205ac66c847308d20ea41d385eb0bf2196406f8a351142248c389812c81bf0fbc2fc85eb0a261b6c28f8cd901be0c040bc85c302a20cd4455892f0cc604b60328cde81bf037c0a888ab125e27ec4de8a2913d625dc19c812c82a31c4c39b8ddf11de05444bd419388e2009c0b086ab0d8e057449086eb07de0c84100806d02d6336436e80e903ae11cc1f6801508d208c41c382ef0fba083c0fe82530a1a03d448681b50496037c13589830326283447b85eb0e26054463a86590dbd09ae2598e02849722bc1de855f11cd08c623884690afe080e0fe82ee840302c4074418982c2171c09a406d82c204d435580e90642005400e83ef0412080c1058467031217e403e82ef00da1a9a0c4c0e9041607cc104813508ce0584355832108e211a417786a7063a409c2bd850d031104d61378471004e03a410481fd02ce085410781610d8e0c841f983ed07e2007423483ef003e0d344718a0911fe0f0410082d90d623e144c881510462143409a89f70af615741c34231803e238c2308015004e03d43fd82748403238c0b083f3002a0fc401380f312e617c419b89e71f0a3dfc4c840e982c20c842398461002a00741f78201003e03a4118834d04de0f041a782cb07ce01f431a8a31072e0cd416f834a846303a4100816108e2009c118834f073643fc412816d04961c3400a80270682265a125c231040205841a786ab0642147c286838a84630584355847308c208c412586e504d5092e118846707220582118c20101d2119c0b083210bf217ac12585c705de147c36d846705de144c118424b8d8e0e7416f815d0bad08c6238846908ce0bbc2cb858304ba155435586c7002a009c385870d0d1a0d0407c8199037e0714196824b05a222244d0899d12aa243c08280dd0d5208c4032863885a30eb41688737124626244f98a2111420cf41c942d1945225dc45589fb125e0b441988105081e13f20c4c1930f1e1d340c4433782c20c8435586ad066d03a6074816108e611841bd86ab0d5a18da1bdc37b01d205841aa8201064211cc230852d0a3618d41c5c15d08e211a41f7839b0d4e0f9c87f85790716094c0538387870e109c2168cc8870f0e1c77b437b82c2119c13786ab0a5a057435382ee81d308041c780e907320dea074c1610a4e007c363832107e60fc40ae80e90d2a0b7c3558336873305842e3826e871f0584293801f04020c84346867b06f61a9c137833701d20b7a1bdc1610a5a149c100834d12620b7c2338321071e064c39a818884030574100816107321aac1bd86c708e20fcc1f880270d2a1bac170c16b05be0b821c8c2ef0a3e0ea2170c1610d560c842308015004e02241c880fb05c10ea6190878f03121cdc1c7420182ba119c0b083990d560dec363832108e20fcc00a83f1004e0fbc34a86a70bae1bac0b5828d05de14b428f80f3074e080406f84271bf90e9e46d88c30e6e239a146c02708e21b1c35583f307e21a54375816b0bae0b2444f897f116e0a3445f439982c21b1c1cc834d04de0f041a7815d0c9e0f9a1d1c47308c211a4204893503090e461f6801507e2009c293839087330dec0b0832107e60fc400f834d04de0f041a783e705be0e9c19b86af1f090dee0b083f307e21ac400f837b069a09bc7c282c90f4a26421bdc16106821b1c16c83f307e21ac434a86e508ce1c341cc837b07460bba1bdc01508c2022401384710d8e0b641f983f10d621a54375816b08ce0ea4204887911850d0616c86c708e611842eb8e191fc108064a98ec88373063c50b41618372119c18d82cb03720574100846702f60c6c10a834d08e611a41f7922b06820b2432f854502c10d0635983f307da00a400a83990bae1772100c20103720d02162c42d233508060dc847308d2)) (q (ReplayFast.packedGroup 6 0x9d62e190cf1f2241647de426f8036463a136ce5f01ce1f6412540e781ce349a135c7c31f05039e07380a7192909762138253a02a410c895424b81ce32520facf3b0ea9066e03f8005184504b6365920281cf04b414c80e6825b39f40fa819b0c7a04b20cdc1f501ce39ac125822900c612c405c86190092123421584b1057a12bc2b19029210a17542f2914b0fe61fdc3fa876d0dae1da4405806b00d212dc130811d059a066c31885a507fa1fbc733419b878212bc15e80050dca3fe439081c707c2066c0c280871a4d066e3728e0101ee066c43791dc849707d4096c063096202e40968e7e848b2024403880b0dae1d9c1fe83fb00d608b484b42038aba419a0fac1f504ba07d473582451ee2080a0face6b03ea39f4215824a84630054024842b100e202c7d182310ece11ac25586530dca01ac13082528497121c7ac85a51cbe0ff404f8d9b0ae63b4c73d41f59cd6039c72f84b11cfe04cc6cd842b03ea2ddc3bd4245848a092c12ec63d1cf9092e215848d0495094e50582cc8497397c73e916b090e4522122c85d100e3d3c25881f59cfe04cc80a8d9a81cf07d412280e70496266c7358e7d04a619a417242538b9209f45d68986849707d41228063096202e4258812d111e092c14f8e8884972f740028f3481cf09140fa824b1cd62f345e482531b2607d4024848d0856001412e8e4f0cca039c895425d979e3cd2129c24503ea04b4125ce510c7a14c2122c1f52262392a118c0491e9e1fc484991bb229508be002815080e3261c128842b21e21f5c19e807083eb08c41178e6303ea0a7c690422f83ea08c46908e471cd609147238063096208bc73286671ccd091613e85c310ca261c0b785d50c02180c297852320a21302118c1f504620912123c48d08560fac42e898722d640148788809100e202c2cd85a910b228cc3f887671076210426690672172200c41081051945071e0e38056848b0cec73e42319c9607d47358625040210ac03184b1045e39fc0998667011a34ba117c0b9021f1c94867827d021e0af411742039b423a220face6b03ea080c73e82158cd23a02101ce4b04fa397c215848d10ba201c3f8906710161d9c4c3803700920fac8b59005217243c42d2833d020a093c121826904321ee47b6909702550806246842b22d64014844898721e2166c352880b049e1d9c3ff833d217107d672581899f62121c70c827d219e170c30e8188836b1fc45d6914a83270ff43d587e883130ba4120417b848605e620c80c10c010586171830314f5054600a803916fa121403f82bd095e11ec24280391fd61bbc32f406d8a7601b429c4135808a124c403880b1e9e1d9c4ee412d8962049e0998e6a821f12bc30c8725057a197c3728de51209042616a82d70e9d03d65758af10e662bca074c6bd068a0c0206fc0830aa22512036c6b912ad00ae4d98128805300544b08ba90e41007607d852501e50056015801d002a09ba013c48d0e1e40d420a401fa47a35d200ac01f0052005400e80271472148c00e846108d2131c09a40278d9e009c014c0150a3e14740b04027803a0d7200ac015003a0b2c16480e9003e037c51c4015803a01b4364801f02ba005401388b30a5e04d2013c3e301d20b2c495833f0592253c4f388a700520cf488d87b311020bac4b986b1072e248444f83a311c50056908820908e2009c0fe816712d2005410780f5042a099c0848471004e059c4f388e3132223fc7bf897281d311cc230863481bf24ac4f3894f067e295a036c01d069900a600a802711e90076014801d08a2058200ec02901be0074228806d08e211842348027098e34c42ca838505c1007635580df1efa01b406f802908e6005400e846907de119c17784c50a5a147c2898321075217ac2fc88b10cb201f4114810f01d2243c44489b1134226b4032863f191103a63608737075a262445089f31442248c16980e8821f26f44ca89fb115624bc51483ad05a61b14074c06506720414127883904d9037e014847308d2037c26281610d56119c28f815d0d4e03a418b8315069e0d4c1d485eb0cb20b3405282c281d300a406f84c502c21b1c0ae85d70a3e14b400a80270b2a03a41c2828d01f202bc0cf40e98052037c26281610b2a1b1c0ae85d70d561a9c28f84670a5a005401383a90b863ae407c80af033e06141d340df805211a4474402981d2037c01482ef08cd01b616d86eb02a100a6165815d024e0e6c10480df01d201b4212847108c200a400a801d08d2009c164882508ce05ec36386ab069e145c291852f08aa17dc87f85790f26090c185816d013a094c0878ca71b4e03e47118e4d200637ca087c22903263fe40874127824e037c074806d08c20054013846702f61b1c355815d1242148c297808901ea0e8c47388cf0e6a236a093c0df01d201b42338127041e14bc34e412788ce037c074806d08e200a400a8469004e049c2bf821702f617f42fb85230a2e03d4129890d048a043c75741278406119a06fc0df004e049c036852b002a147407a890d01d205e4233412781d2119c036820b0a52037c23884690a22165c2c181f50635037e03680e908e211a4096820b01be14a428884670b2e160c093839b0635049e12e846707de1184093884506ea0ddc4c6412d88ce01b409680e902f314a418d41518d8e1aac490412d88e2009c096882502d5) (ReplayFast.packedGroup 6 0x8642c68cbf053a35246428cb50342063c2bb402f8c7600bc3348eed0c760d5c707402f930e00bc3618df9175e091a0fcc04f17fa07e465e8cdb0ae60c2c14e8cb48617065411541f98c760c2c334804f17fa18ec24681f91c82068c53b87790ef63d3c36b8767100e12dc7768759145e16a40f041f98316031c7d7845f08c611940b58fa3210a03f443787e9045607e4773430b891a0fac25c89871012201c3618a331e9e14f453b901d0342414c7138bc1048d09b6898825d014e18ec04f8ba3173e36cc6388321048d0976073825d226209b216bc54b0c420b52136d0d90c7608a491f804f1dd2109c5fe8f1f213e35240138809100e06840d186d71e9e38f450f854d04a2414c70583fb09be0ff212ec09f21b2371a0c4c16101ce0e140c4825d19e635dc6bc9015208604a212ec0e722620b5c136825d202a3d3c40381291dd909b6775826d014e337a136c04f084e2ff479083571c1a0c2c1368341203a16a43bc877b0dae1d9c0f08a2e85af36cc6e480a7084e44ac4058767100e1fc440486d70c1a12341f58c71066201245179067001242541fe84dd020a04742d482731036473c6c8418982c20e140c48d7502c20e140c485c304fa0b5c4cf838b80ee088c2f4923685af12c405c4189a262039c0c48f251b8e3ba480b82d6870b027c25881331aed0dee0508cde86ef19a47944369890e121477441e18b12109c1ab8fb903c2047c80e881b05f901c6306848d0cca109c895880d105647ac14c915300e10d5e02784271f6e04843b28763140e42ec36b8b9907f5064e213819306ad0d76128882f113a17621abc48d084e45aa1a6c58d0b123cba0a3c049085612343878027028e202440381210dae1fc451783fd106e104a0cdc141018e06344764161869a05840cd911086a73bec6bc434f8cd235e21a6c161033635d21a5c0a11ba10d162c48a2a85af109c246923f096d066e053819a83f312ac2a6818f00fe00d4063905317be022483481bf08ca07e46734253852a3b32118c2bd025908be36186c5082106ae0638bdf05ad066e11880e7045e094c0cd829919b9066e02780050856066c5fe81ab1df644ac84f85851e523bb4791807f18460bae2559087120106ae215804f17fa12341f5880710163d3c3f881090ece287c87b81ab2296419c84186c304a209943ea8843104613e433a84d10a1e17620cdc42b1dd2121417583451e4a066c78f848b02423f6c705419b9882066a1a2c42b19850cee090848a85d7013c403880b1e9e1d9c7e58a77203a3edc78f8e3d034241547054253809e01fc0028ca51d3a2fc4758842b17fa3abc1298c231d65094e2158252845f08c407384b105d62da46388cbd026608bc66f42eb80fe0014175809f174a36cc225802d1b12048401781470cca16246e48c231b890bae00284b11882371c17581511dd1092e30b87d08463039c125833b053208c21a0c75903c20082118c427009e2ff4118870f0b1a42242468cdd06821d8c3f48fb7229a0fec1fe811f03c216b480e881b0ef60cfe3fa906e8677109c6528eb106763bec75a433b97de2fac09a4071809e44ac3328807208e3d3c038901c8497109c246824b013e371c2d5916b064319a46e542eb9e4a04cc6e3424b896232945f58bef1b4a3ac409982470cd23ad2118c80906421b5c8a18cdc833f0044817416181ce058405380a119e63dcc0278d53084e0bac6bb8427014233cc0278287091a11549248809100e1b5c3f883fd13aa10520b0c0e7000a08c469c8b8718c210ac024824b05d6354c22584831fb6323c65d8185033e341427581611a8d0bae30c82eb19e60c6c40382e90e1d0bae2b185d5004e0ba62c68d78849731845c38005096235dc0998cf30496354c65d8232849735dc024842b17fa0c849244233852a351a118c0e7090e08cc7ac85a5013e092c04f84872082186403f8f7105d232f46d9842b0462427a173c4ab05b20baa125c4270c4a1234125804f17fa45a4844870f0b1a0d048ac424b884e31c46d2916506421d5c6e5423381ce08cc04f8f711dd632f46d9842b202e12f4776423381ce027c21382e7049608cc87d82951d5d08ce19f880b0ece109c0738c711b4a3714024806b04664592125c24b21d21c3a173c2e706760cfc387858d052a3ad21a0cf4f0fe21eac50f90f720ba4284128883c867f18944038295084e3acc65287ab04010cee2aa84271b9231c46d28321097a372a190c049084e1234404880710161b5c3f88767145e0ff4833914d1f6e16b490d42e7884e092c844870f0b1a3b446048f2919c2383c6e580491f6e1eac3b1424b884e201c4058f4f0ece092c1908c090662013c1738fb7066f405466f433198e244bc6c443219d9e40546d6424b9d263024125431d8bbe168a18dc04f17fa3e8c18bc4ab1ae50c2e2138dc9009e35245fe82ef84da3c82175c4ab210a3d6c16a42e98b1a3bb2173c427009e2ff42468809100e1b5c7a787f107fa0fec87b90a10b5a206a136c1a10346415471f424b994a37c409090b881cf39ac136824b089e0a1c07385c905cb182422785c921ca0a1c293894d10e1039e136824b01ce3dcc82b42e185b2154a00ac0151bad07e600a81f88227005408942df802a315216dc0151fcd0b6600a86e885af00545db42d5802a11ea168c44d1f1d0a3616682bb1fed08762a6821d0aed))) (q (q (ReplayFast.packedGroup 6 0x103463882e510121db436b808707f60ff40b7829b09ba169465a86e1243e08b2172c1b10e1e028c206831685a304fc8c3428d8012021c0078229073106c6004829f036109d67bb88a884030a7c00441b1840206c4131cfbb001d06c61318009081a06c412580b101cd06c620680090362098c05880e700563c9a135c4e708090806004820104c7103400781b10c7609ec01885c30716090a125c17d1c1506c60d8800f03f309ec0fc4201814208020d8c009014200cc0d882018c5a3ba20d8c00f05a208040d8420382fa3832100c00f02de09ec00480b10402379413a89788403002405887d911c106c60d880a1001237243c68eea8363003c13d9025001e09ec01885c30e4a433c1ed8077129a2434146407d83023b3a017c28308321ef42e1888700621a1c867894d1f22416417a870300fa1a5428d852709b50026206802f03ae00220c9c541049501c67c7851d1ead00be1358203005e01c41a7885c80e3098c0c9826b0856080c038840d01ce00bc24683eb1012201c5198d730a7a12ac53c4193805e0804135842b040612341f58193146606c484f88071e9e1fc480e8561214106c62ac85570361080e0178d7505ca003c038861904d6080c213826302ba00bc2e18f470c6242145b580fd0dca1d8c3f49083145e098426e8f91048235cc7e486b7235d0b96038861904d6080c2138263005e3b4c1fe85a51e8e2dac403870f0b0e35e2135c40d0726039a101c30b00e2003c017899b1aa50806206839f01cd04c638b80fc820313b48e34071805e35dc080813106161034073802f016208041728cf300e2354a100c40d01ce02c4007827d005e080400785c9007e112c203845f09ca1834332802f091a0fac89588070fe20b94024898720ce175427986050a3e080c1358f4919e509ae0178d72840700bc1d68cf2840310ac6304101805e35dc0078625081a039c11483eb05fa0e4c215804904c6080c190914d040201ac19e87ab0fd2201c51783fd213e1a94135821f0201098e13183a885fb1b8c00742658b8625320c4c61d0311098e206822d8146039a0d9c5b9080506c617e901c832712343bc87f31012390a0b0c37b1b91056e0ad901c801f0e140178d39072e10341c281610362003c0c983a3009210ac0eb83eb0b2208b41b24193874601240c9842b036508b62b98263145e0ff43b188070d4a08b20d9c2031f31003e0d8838503660994190815d06ca1704241844b080e004c0078c8f09d6186418e82e70d210d960178d7684cb0e141db4263895632720d9c3a703620e5c206838502c206cc190844b0b220124215815d040601a408e86fd1e6906ce2aa8049085600bc24683eb040601a4035826504c6441442e89871012201c3618f4f0fe2042450f901d20ce0acc322810303661f42101c42b0ec61d9c3d58c58836713447ea41b1872e10341c2816103ae00bc1d383b31ae60124215848d07d63b4c1fe83651e9e1fc40848203143e407486890670e1e06cc0d886c304a21584404880b0fa21d9c322806b106609943e6436588563b4c1fe8a2f0d4a01241f58763100e08b68a6806b0e1e0994116826b0203002c08080d5099e0d921d9c3a7070a00bc6b98397070a00bc1d983b71aa600bc31e8d76876f00bc6f743b3875a00bc82542039e9e1fc4101901c875b10ac24683eb130e21744038f4f0fe2287c80e90670c8a15742b0903e875300bc67943a7881a0e140b083a3805e0e7e0518cf287370d640b44397881a0e140b08393805e02c46304385891a12c41c28427053e023414b8397009208041cc80870726041c19381470dae16340f283fb07fa19ac84a88510ec61f7c3f88f3f21a10e66213848d0ed61dbc3f887670fda43444d5914d07f60ff4127833d0b361a943ff4397852e0e1421391a901190e4e20680e7070a109c40c4385852e0e148514391809e0e3e1f5876b0eda1fc408490d10d8627821c2c15d053e2fc479a8eb086af105c32e435386363bb21a0cf250cce3c9a198c6671b9509de2568277050a071a190c02f1aa50c6e3349146862f300c073430b805e35d2174cedd191d0b960178c6081a7034c00542d78e36197a155c763217100be042840d005d09b6809877884d71de43f9880923a6422212ec04f04d5091e0538c7c83c314f416a41b589560b5a0c4c54b05a900be0558008804f0a646d2400982c2062401780e7036a00246308cf303c235d4141863b004e354c0fcc5c9089e0b92013c4271af219a401341e18c323dcc1748d53084e1c3c18d8806801305840c4802f036a33cc073842b03c20d4c679842b01ce013c5fe8d7309561234403880b1e9e1fc43b38a77203a419c0048d17034213cc6828b630a9a160c916886e83c310ac027863b045235d430c81f90ec61fa40048d0503c225d46a941e1828e28bc1a086a503c107e67a78fa324720c5a0dac0a102c20624017848d01ce0014630842b03f2091c6a981b505d212da0dac5c904fa06d4403424798c22e045c2863b069e091a0fcc4af01021ef45c382291aea18640fc8d531eae3e7426b869083f331841748146805f039c12e826d226200bc213842b014e32f2017c0a7005d009e0278bfd091a411c25c900522d60aac4038b990b4e3d3c3f880270bb243dc8d190a0805f013c5fe8037000a09f40fc802f197a336c63e857307fa16947c8824319c2) (ReplayFast.packedGroup 6 0x46c76c850d0e0218020bcd0cf04fa47cc2e18f4720b21c9401780b1059a19c412d892d13ca0bfc0c3817904fa0b3415483bf0ce247cc4f2822105860f243858689129a0b021dfcec9053635446b78d151ad633c462f82138c260fa410942c18012101c43f86030bd20b0410b816f077e0f0c20785871ae5103e5918aff0e6e2c921e1cd53085a31821dfd171010e1dac7a78bb9117a024c64281af19b5096e13e85c31e8e00bc058877304b610642128441078635a40da83be878700241e1425b84fa0b344a6840f1ad206d412d842508820efa207c27d0012096c203c4410785096e301825b05860f241e182178582107428d821688072c04595873316590b5e2c38ee682ab2ad40aa8a92845f08bc7b4808305a90b0628985290839051e22f8b6c821f12bc16082d6805f00bc08781468727336476f402f872600ba1fcd17723b50fce2358b6e821311d408443f1885a45921b8c36f06e101f603e8e7e86cb1d0c1b243ef9f6645ca1a7c621069d0fb624c8598840b12ac10243e788621c1211ec03b04790f162208b5e83ef11040fb41d98d8607621d6c6cf14c50e4e37181468403080477b849b1b7500be312802f07260eb41e281470b860a0c4a6807707b600c47a3830b1fed07d630c81f4878f359c0468ede878b051c017839321b20f0e77a8ed7198e02fc6af43bf9aba023476a43bd89d23e521dbc67d0d121c2a1d9c7b50786196a1d6c033182d0ea60738e68874f01fc16a4113822614221c9c3932276129c30c85e303e90e4e867814687230e4c1c783911e190e8e09f8c6d1b310e7e1cc8db51cc2068c7144399827e365c0d28d8c86c31c0c1b083a0872f1b541c2439384be3c4a1c8c58b1ce10e3e2c685871cf50e2e5a08b3f0e5a2c1a1c2cfcd20360cb21c0c01123390dee369837b16861d24585437b8e861d0439d8b0886cb1ca43a08b0c869f152c8d640f789de03da19ec1c118390cce1e683c90cbd0c9e827816686432a545488749152d0c7e51f8f67167a1ccc58342bf8a06160a07fcb1301fe2d2415f873b16310c2e15d830a863b162464a430ba0520f0416642e785b60bfc318425fa1d23a020a3c147005e0b9c77a422f8dea0d9a0a3c625006608bc12f84870c3201fc25582d50a9242140a3425f84be00bc18e830b198d0c761178487005e0c2c77e8f03091e161c31e8f591dae16943ce43179c12048473d430b845e01fc24389ff094e18642f18b6e85fb10d485542f5879a409a117c22f05cf129c30c85e30f2a42147cb815d058e110414486070db63f320d8c1ad030206c2172c04320210a362ba842284e313cc2b34269a02201747e68f330db61c5212fcffb04bd098e34b90fe84bf029c117c22f005e3a8a117c297005e357a116c22d1a6a0a6c748422d852e434a100c48f092636fa0f3c45f08d63ef431741838c62416481b41558e662ae209ec551027904062d283f8805f0404017809f03050406017863d0012040460480ab02aa3b82080c63d0012079c770802f020216840aac02f090e410403f8f590d66057430c85b305ce00240aa84291ce23c3419d8e0282ab00bc053815482030024764802f090e410403f8f590d66057430c85b305ce169405381010ef21e6c36b83fd081a10a41c38571236e320a0f3c0ab005d05560048cd0805f00246b481e702aa0574087899b040202e422a802e8403002405881b483cf00246b480091009040680e813f0012040473941b5836a3b820f2c6b51dba1bac8fa41b5a33202320d8c58b2305060e0048dc282ab00246024147836a16bc7ac413f835a0e02084c46b063e197a082c5e52385040602780091f9629dc71b40d38d16097a061c4d905a901a6063818d01f5012604185cb05a9003e16c870a80130804206800f028e123409f842b001201a40f28087021212dc5ff80e70092239414d8100809308bc206848d027e10ac004806903ca021c08484b717fe039c024800f028e00fc11483eb187e30ec7058e5b07c6172413e89e1059a090c154821901a64242034c263001e051c2e48069045a08bc0c1834080d308bc00781470b92060c70980690cce3852034c009027e0124215800f028e00fc114848d07d643c443284b9130e098440488071016093c12187f10ece0864833806900160cf408284d304d21ec40f380c302aa1f3c5f28614830704fc004800f081a08bc705924101ce06c404381831d9a0f8c13e82cd057a371a116c009027e0124215800f028e00fc24683eb21e2219425c82611012202c1218767043208b20d8c00f028e172409f8049085612340d8426384c6051a080c1011d9906c63b5876f0fe21d9c5b890d0827f08040d84101827e04020d8c00f0362051c3718cdc845f003c3718146845b034c03441e5809210ac0078229091a0e3a084c0490856003c114848d07d6201c4058f4f0fe204243b3822f20d5051e0048147045a322c007814703ca08b42158009045212341c8827d219e170c043829b20b205bc76088751bca09c2116c009011618b20f2c147011606c4004862d1979051e0f28147014636ca0f2c1470012322c0a384b11b6604cc775810f001d051e213800905ca0234206822d084e002414f828d02de003c92083270dae0fec1fe84dd0b4a051c38790fb0b1a0ccc3708e0e828f003c114880b0ece051c0f2914c85cb109c00481b1001e)) (q (ReplayFast.packedGroup 6 0x3de17b80f685ff00246b242ed89262e72174c0091acd0b8e2a18cfe85af1b2c21042d3895e016c2f188a30846196c1e6919e8523086411f4263827e023a12acbdf22be461a11bc2830ad108b63058f8a842f06b464c41138a7614e426a8112842300246a7420b9ff63612104c0091dfd07fe2c48e7c83fb00246af41d58b12349a0e6cea705c6380a097c04f09c104ae32e833318d1046630d861d05d103a6002803301d20e4405586e323f903a601980050b8200bc0748631042e1c4c6ec861d0dc60464055840b013e38042cf81cc8233170459c8103120a301457782371a6d040e03a85c11976112c038c6cb0d8e17fa019c587000a00bc019807101d2165c08c8b410e26040a08cc005005e00cc33381039ee21b8c1b88e971a9503a66ea887f0d2103661b288cd161501c60028033001202ac6ec85c10c3a18c470081d5224608b2019c587005e0a4403880330e26165c0fe4033800a00bc3128033188e3cd2038c291000a00bc2c382630e2607f4038836f090609541f187130b0e07f458a81d7041608440ff8ab9149a2b1c19c83b102060f643f28791025e04ac06880d901b62bd459a81190a3a03a4201806504110a46002802f0012199c31280331bb23cd4225846d04e31b546124263800a120c01782550c4a00cc13180091bb23cd4647844b08da1b2c8948c2484c70f8c2c3862500660c7c3638cba84a3127480041df885a45aa002c005023600bc1c881df014e094478682631dce3c8433385a1014e027c66d8dc5062e014a131c0a71dce38ec66d8b97013e3712128c11b0b2e0e44002802f1d0a39cc7308c970cce039c21684411645077e0028f0d000a077c765829b1ae5077e0028d73000a077c0178f21005605f470482971bca3aba0efc11b000a39ea0e6c3a3039a2b12002c1df000a094476483d50236165c2c5802f04e2121c12a8f110e262c3404f8dc3035a098c562427183be00141288ec907aa046c2cb858b005e085c3898d69030209c4050813319a23bd4254805b010e1dc43d6918503e20684451905f08820f2c16482ed15ad09c66b481811b86021c49c81b083fb07f45a083d110fe0f2c1bd8bf30599094608d81df000a00bc1288487014e302412a8217013e165c2c587131b86334470181ad055e04845628ae3177e292a128c11b0b2e077c002802f04a2085c13881331ad2162c0178ef505221c8c1e58c5285230a5c7538de50ee6380c0be8aae84e335a44028dc3093206b415780930ef21db44548de51c0509463898f1083bf001408d8e7082f700dc867827d0e4a05ec1a482fe834b375438e86ef05a902fe406880710561ff41f64005817e046c0178597052200142c381df034a0b4a0efc48f0b0e039c1288e7e834b1c4c5a081fd0e463d548de871d10fe0f541e983cd15f21b741bd81a5158500162c3836104e21c4c5a081fd0d921c8c7aa91bd0e3a21fc1e583ab079a2be436e86ef167e0dec5618373034a433c00241a5834a077c3e5800914921f6c28d85270f4e2cdc2fd8b30800b2b0c00280e708822c8c2168301027e05a416b818f014e3232138c2711cfd0d862c380051dd61c4c5a086c90e463d548de871d10fe0f343778ac3073e433c16b848704a90a4608d80bf005e0a4433382d3813e35da148c6671dd6199c73f866704e30a44247858704e10a4666f80a71aed09c685288071e9e44dc6e442518976076e254805b0e26123c2c3880704e22eac3fe82a90baa228c83b8422835306c40c09214817f161c08d802f0b2e0a443898667168207f43918f55237a1c7443f83cb064a0c8c1d583cd15f21a2c3448b3f15be2b0c1698373017e228c07385090bd20f5c0d481a5166e2cec88586c504a21d4205fc5870cce1c4c5a083cd15861bbc3648085000a433c16b8399027e02fc18081db00550c068ab8c6a85af1a2433d831502d247d48be80c706020d82148c11b05ae00bc775808b091e161c017837500fa021c148816086eb022c2478587005e39fc0b090a510121db445482971c1a379475942d78236161c0178eeb017e02342138cdf1e02015414391a7091e39fc10180870ed61dc47a787ad1b9206b404981ed05523f8a138c4a900b6199c2c384990e2620344038bab10561ff42ea89f50846116c13842c18012331a12dc0091dad046e051811a842f00bc78841fd968246f4583411b815602c40fe815d023647f2107d09d105a2b520fec1fd02ba046c1078217052e31842488667005e10b4838916b10161694318887f04b62ddc67a425b885a41c4405866700121c4c5968b77088233ba10bcd39017e3292107c02f1aee00bc05f8cde83fb00bc77782d7041e12ec4038f4f03fa316c6768ba71ab107f6017815d02360b5c777820f0976201c7a7829703f9083e01786671dd5082656888cb15b507f67508da31252327a08dc0ab023507567ab85cf0dce38020dac1b507060de457441b595120dd453e4187947e0c7c0c3874b0e722d2a0c3c31f147e2c543988b1082f7170c0bd41798a02106a08dc6e3219e170c392802f023605e40c38ed1053635e20c3c02f219e170c392811b02f209f4166894d1e8e4164058877310ea06d40c381d5088210620dac009036a35c20eac441083a085c28381d4830f0e4c1e3411b84fa25347c883db23e60f8c1f283df121a1c2c4f2820f04420cb410481fd1f12) (q (ReplayFast.packedGroup 6 0xa5c75181e70b8609f47c8894d1e8e07cc18781c3030602720f9c0e7001213dc0158f0283cf0014781406f8952016c051800923d20fd4258900f000a01bc13e8f370882179c85584191e463a0428386db224209e4720406f89620fd4002806e837700247928eff0922028c80781af9cfa10b40ff90a510121db436b808702de0c24125822b003d062608c802d031200420ccc0051b0906266ba80091abe016c1fa84b11ea6026208cc011085a02346bb8011085a023408c801082af0684660415184fa09947a9411999e60114248842d055e02447a788071c6102660028d78805b00b414f81fc805b00440168883053e35da016c011053e08ec016809919ee441c5ca8b91045210b409a84b88133004414f823b0cca1834216912b101a20ac8f5916b17020264679402d853e4442008c011005a32f2075c1ad0d3d00b6008802d0581037e14f8c5c805b0044016848504ae1e845c78cdc805b0044016408f855e199430684932256411c404880700061eec7a7886b0526055c049402d98c200b466e829b020632d2016c29f18c10046008802d011e096c0ae80df05ee0af4096815081bf40840ae80091bfa002461080450156039c09080e31c5e167c7a58ec71dfa05fc1a2408f896200b401783ab1dd200440ae802d075602ac72f809f1b66124c1a988071e9e40041cc8e26807300e424284a7086a06ec3e086d501bd00b6016809f002100b6008808f04b60bdc0048f01005a3dc477f402d8012199405580e7005a37f407181211c5e1f5c2cf84251d8e24541518ea2805b00b421280ea811f00440ae81e706d2023c2588db31dd202ac72f81890b4237e4090811909263bac5a8860b055e2e9c873877f0efa109441587ad146e43142ea800d0706192c50b81a1096606ba0c4c0ab1cbe124c71390010ef21e6c0c48ee70f3237e460491b71d81062624980ab1cbe389c800877d0f5a068c0f98e9d1f6206243b98198831301fc2528189181e03242dd84410e4a09f420c86b11f4d07ce72f84b11ea6003450b816f03e606546fc8eed02421fbc0f541f3852a3b020f3c08f181e36cc77580450cca02ac72f8bf91dce0a6474e803703ce110413e8f530706006c0e2823f23f20d0c5d941e79b66397c2498e2720023d3c4038352811f023c0f38b8f1b8d079e89880ab03ce167c5c782531d61079e0f381f301c62e3c71e41f3890a3ffc5c78e0a83cf2e3c73e408f890a023c12b8026811f02ac0f9859f011e3b3c14a91311d65023e8988665008a079c5fc84350f82121414c8eaf0b6a023a0f3d13103cd07ce89880ab090a079c0f980e3053238820f9cfff053237c20f3c2991c9503b60d18fcf200103ae1a3912a802300440ae80eb00123b5c25384b1005e178c22081790daa09a43ca893d0db21c5413e887281d703b4008815d001212c401780eb03b506be0b781ea81db00440f383710022079c676815d0012353c25384b1005e355c1cc85e322761104689841b1aaa356c2a184f3035e19a407641e782ba04a20a3c6691acd04a607581fc802300440948eeb0962028c72f81111dd20464004900f1dad04a6008815d02523bac0a38d530012322c72f84b11dae04642208c0f1ea63bb400c800d005605bc26082590aee41a46e741479aa63b0472f818100563bb2094c15d002236cc6a980091dae12c464581291bf204640048ed71dd606dc7138f8123cd04a660785e102330014776401182ba004408c8128827300246b14129825200246108f348253082425880091e0204440518e6a823300440ae8119028e028c8968f251cfa3c7c0948f2682330a7c2588d770222028c693401182320044258815d027202e2008c011023307f4004811903b70a7c77f411983fa002414b86e31d4500460ae8011053e33cc6bb8d73008a18343328d790e263bc2008c01103b604620f2c6cd05ad076e0818340836b37443338dd2833b44146c041198232051e2e084351e8e1b5479a40118022040c7928dc71e3e011415786130c9a1c4c793401180220466766829b1ae9004618282ed0022076c5f38fdd07dd004600884351fba3e3c0ce9123023213ac7b58303036a0eca008c48301060b3c89185c1002213ac08c870b076e1a0c30e82d903ca07cc0f341198b8210d434881470daa0462182c3070a8d097e09f89cc83ff07fc78f41db871e097a0eac1d51ae504a6094866703b506ce241861d1e6206ca06fc5bd0ba2037a135c6f306c908be1b386f3045d023e31284910c76129428183830a9a2d440d086230dda023c2bc8f4f0b0a0c120ddc43504d504e621b84a5106a140c2c886d500be0ec40dd813907090ece2588ed100663b2a1d8c4a50b2220d4281884d001a005c44d8c2e870712941c143ab82ba03ae25384350daa178c075879504d10e6689d839887470abc309854d0aee05ac0d0835914fe191a1ccc4a706a20e4e22086d486a3178c253901104d2006415d83b30f2a196c23a835087073d4c281854d0032160c805816c86f33d3c5d34375857a228c02d84af051b178c146865a86e7006c7a941838572060a133c27d0832099c3924371801244e46a7430f8ee60c3a0fbc27d03ed0d9637a82d484ab095491642ed891e0bb21b0cf6121ba1fa218bc587062d0d2638186348673002469a431f8926123c67a4317817e12ea180c70d06c61c1a17bc0091b79) (ReplayFast.packedGroup 6 0x3e0018f73004e00440078003087248f2013c003014e00440078f731ae900460588002801f000c007801108723aca008c00f0006029c1528d76801f0a7c3328003014e003c0088d731a4e030467940118142000a007d01900070044007805b004e014c64a802d19b60024663800319be023c21282890086026c670408f8006003c66f802700a632540168cdb0012331c1728bfc805b003c0048cc70006053a013c00f004e027c6384027801e00b4160400380b600240298027001e0274047818f01c2331c64a82af0006109408c80df19b6437c0d686608233124451b90c50baa046480388f080070abc332860d07d2436c8ca90471012201c29e80030f763d3c149864706b206840b441198032010c7e9857681c3038408c408f80b60384029800f07d204640478425192a321408d80df05c6336a08dc009198e124451b8f530baa010c81e877f10560abc478408f81c2046402d800f011e321208cc00f18e1038604f809c81bf0c7466d405b801e016c66e409d8012003c02d802d01be332a02dc009001e331c02d84b1005e003c66f405b801e12c41fa80e1005a009c60480530922003c1f4805b084a431c862800d008606e404e824718e232140a8903d017a09b4652405b805a009c0298491001e0fa404e900f00b612dc40488070f763d3c6388613055e191c3e790930342068c29e8003190a0a4c0c7839a80b7014c007805a813b003c64a405b98063252016c00f18c20574008800f004e014c016811907d2016c04e8c9516d2336c6388cdd063a21b4642835119be19941528cff17ce329429e816f04aa487a02dc05b011612c4008800f00a600b408c8c9519ba0444808816082330fd425880e1800a3382016c00f005a31840a88c00812f431402f800d0032129436a8097031a0d7c834838480a7014c00782c0813b124c04e40538156014a04ec48f18e5014e007802d001e0044070805301390386007829718c102761fa84b102363382037d00713a1011e7e0876a804f009c007815d008e01bc0048cc70732325465a8cdf013e31c404e80e119b60c740d681190cda337208cccb5052a05ec65240e18012331c5b480e119ba140c1c18f5308823eb40e281bf001a006c1518f33194a08fc8ea82c3059903860048cc7052a014a04ec09f18e2325465a85a119ba199404e8cdb018306b43308c48813b062c06380350012331c5b480830a9a41545ef81bf054632944318249065a0bc414883a2808f009c007806f190a32d41ad8c95008e12c404f8c710346027466f802f053a337204ec613055e191c3bc879b0f76001e003815880df003c65a829b18c1011e65a8c9502ea3212013c0ab004e003c016c4c918c1009e05584b1001e00441fa8027005a003c8b3402d800a319a013c011001e00b42128009004e011c62e8cb104ce0a846504047801e3184007804700a705446524047801e0a8465a4027801e00240138c5d053632c2016c0a3011a3182013c15d004312941c985e0802b030400a400f805a027c00484b1001e00bc0168011085a0fa40ae80211b7a371c0138dc5091e0e646c88dcb0a8619a42c384b4804f00840048ca880430024216815d008a009c055805309260024258802f085a008473e8eff1c16048480190bb1a1e38f42c28156804310b402380212276002460d8c1f026a3bec7814027808a0024216815d004e02ac029c053023201bc5fe81f71df901be022811902ba07dc0734053892610b4258802f008a014c2d58021042a45aa013c009096200bc8d880270156011c004806f227638ba037c493085a40043bc8f4f0dae201c1fe86290971011e89d80e6804f124c216905503421ddc4d7811d0ef240ac1394021892610b42d58f6100421fa43f68f4f10160382007c00f005a00440138dc5008e371c1fa84b1000a372a023c42d1b9202ac6cd83f121f6202436b83fb0d4a202c3b3880d1056201c5d18b9f001201bc1f486650b4e26ec0c9853f10ae200c408883b013a011c2ed85cd1b9502767db84e2804f0044216800f008a00b40558027013a014c24383b90232433c7d887251c321adc3b9861d0e1504667258bfd1d5d014e73e8bfd1e3d009e73f8bfd1e41003e008802d001202ac0138053001e36f40a88dc6801f01fc08c84871f621c942e190cf0ee61adc7a3800e823309f4004842d1e4a3bfc7a9894d0b4a0ff41bc87e880a701bc0298dc91b4a0cc40048dbd085a12e40ef880b0ece3d4c0218f9880a700242aa806f085a04647258eb31d4611042818eb50cce40140ef8053163e1a940908b78823301142aa806f085a0fa41dc8e7f1e5216348528a1b048a0bbc706402780de009c114827d0232060c6e4866503be1694904418384fa10b404e8f53129a16941bb916a813b01145c54027804e10b414c8eb317de2fac04e4119801210b47808dbd1836307c04ec135225501be24984911b9100b6008802d00de10b4258802f011a0a7c051809d035e123c78f409d853e12c4017842d011a00241ba8efe80df00b4037809d00120af40518d5f00b6178c16988f90cb60cf48ef409d801212bc15e8d5f00b60a34451406f80de12c4016802f00220fa40ae8cf303fa35d46b980450c223e2c1cc8d1680df00b489d81fc805b0464016801102ba06240dd806f00123c041fa84b1201e0014794406f814601bc00483f50962))))) (q (q (q (ReplayFast.packedGroup 6 0x130c19980ce823305cc04740e3894610f41bf409982720464071809882631884098428988ae17d213ccffb00a5087610e82cc83fb068c0fe427399923f1c643426d84fa170c39290cf0ee625347c882e7121a2eca132c54f0aa216ec82c42639f9e26ba072c5af1b2901ce03980e4835f1fa41fd417b82f606ba095c12d0255096e89d835084ab063412a42598936098a0fcc43303f1094e89d838281d31554074424b88ea0fca0ffc1ff0615080e10190408493153c86542478c8200ba122c0a5005d08ee1da802e846f0ad4017422984060b7a102c12d040901b637e806c8093120c02441c7895a071a113c2d90e0d085623184c6842316bc34d420d8c5e3654700420b8ef21fcc5ac4209827e04ea0bdc29f02f5080e23f802e83ff128c017400b88b2002a0fec1ad013107e624f841f2252003486641cd835a068c68c4003800607320eec00303b907de001822683e7000c36841ef800630120f6c00322fd079e0018f1a83cb000c61841df800630aa0eac0031d9106ee0018d6c8373000c61341b5800639da0d7c00318bd06760018d248333000c68a4193800635c20c4c0031865060e0018c2c82f7000c66a417580063be20b4c0031e2905860018f1c82b3000c73a4157800610ba0a8c0031ad1053e0018f0e8293000c789414780063c320a2c0031e3104ee0018e728273000c669413580063b8a094c0031dc1046e0018e5c8233000c702410b8006380a075c0031a05039e0018de681c3000c78b40df80063c42060c0031cf102fe0018e70813b000c6ed409b800638e204cc0031c6d023e0018e3480b7000c77b405580063312029c0031de9012e0018c18808f000c66840338006324a016c0031d5100ae0018eac804f000c724401180063a9a007c0031a6d00266e18003800602840048555001e009c25880331b9500260078dc5000640640048dbd001f000c007802704f6170c7a3899f0446009c2e1894d000601dc01884b1005e1154445400f8962003c013802b00960014029802f008e310c00880090c4a000c016866b10a20a1c6278f0b1e5e48940d68e17115205f42708b5702461dac3b887831e9e1eb484683af03d9012e023804a80a7000c01380a7008e12c4017800f0332000c01380a7008e12c4017805a808f014c14b8003050e0154029801100123a8c7579225035a4864023808680ab014c14b802b0cce00245e8800280a7000c053904b0055012e00484b1004e00bc00190191e0100b62588027005e0d32015c0110012124c2588027005e000c015802d1e024064790858917ce0a1c9128202805b00ac0018027014e12c4017800f05fe40640cc402b80560a5c0018027014e12c4007802d20320262016c003014e07f2015c0110012124c001802b1d46015480c84431d5e16245f38389243100ae00180a700220ce480c80c11a75004601582970022039c013800f000612c480c80051ca500ae04d80110006009c05384b1001e001469740278006009c04e80530142012c13d80bf0c5a00b46e08ffb244a0d2c6c5817d0056374a016c00300a6028405f808d084a009c13d804b0926023c0168ffb203248947098e11055e037c70a408f813a02fc0138003011e00b47fd901901d5023e0018589035a13840478b56804f02fc0138003005a012c1439225052e37d2013c003013a02fc01690190142012c454876d1012038405f809d11521dc43d6876b1e9e05f4001802d2032009c1b7804b092643dc7fd80eb0b1206b47e58b57211a07b40268f25187630fc09182b300561f82075c17d00963cac0158f2c804f000c050800900963b340c080870eda20240138dc1203203867fd8dcd036a3122013c04b1d9a00b415080030096009c0d48ebc817f027400180a10096371c00180a70006012c09c90191af61624025800300aa40446c090191af6110c249819d017e360a04ec00300a60284025809d011a10940088d9d01ce124c02a901920223a0c74482af1d16037e0018667062d027600180a70096000c0588d2a80a7012c0078ee880970a7c00180a70006014c05080df01c2042c08c8cf3000600c42c48145050e0c7c1f48063035a002404e836f01d6115408d80551ff6079411b922518862e5408e8d0b0c22462c68d8d850cd20c6c5fc8809100e203c025804d1466064c7a787af0a7e024c0f782a9055a1d6c1eb820d0f060c447fb87db10420d7c3e584fb15961454564411b80122dfc6b28147035a16240018145050e2fe46248043101e21c43d7811d027605240f782b71fc5027600180eb013a19a4105809d0cd20ba204ec009035a16240018bf91892010c40791e110e21ebc08e81eb013a3fec6a5817f1a15046600180a102320a64675411982360a6408c411b821603ac070411980060ce47fd8d3e8217037c6b940e181be000c050831f01c200440738ce91ff61114696866503aa34bc05fc4bb055e02fa070c003016234a2029c0df001e355400780111a42162400180a119da014c0d68ffb0cda356206fc003014e000c80c81fc813b35140bf8d0081370044001901901cd023e0218b9280b7406417f4053801e0842013d0191d6d003e01380031ff6003a013c009001e009c258802f1dfd009e00181f90006003c7fd802700121712013c003014e000c258810b0252003e013800f005b002477f8003014e2f52013cf730005) (ReplayFast.packedGroup 6 0x62c057815d0956077c0298035085204c41b3408982b602bc0564035806a41a404482b70581056e0a8802d02b6163c105418387f6206c19f40fd8d660c02016c02d055600b40c2802f09461864842804508a208dc2c2815d078a01e40c18e1f1a52348c2a1849b027e0964214877d01fa20a48704183839a060c0d78d608307126c89b877b0fea080c0fa85d5044a357a03cc02f08fe128c30c908501060b542a78551042100b603c802d015e02fa016c079030a000401680af028e02bc0ea8045226e1de43bd879b0dae1d9c0c18195236e026a0cac0af053a07520c1c15d015e00d40c580c7073208a2016c0010372065401a8063015e05740b481830112117c23283c500b60e1c5b587e91ec208ac01641b9800244dc3bd87670ef21b5c0ca8035008a02bc0ae808908be119484283c50496053c89b877b0fea06b424d804507d206e4029808f085241bc11287591f1642c427a824f03b1092e0ca8035018e08a6162893280f301e42d841af8852125c4d7875921321dec2d282610fea0c1c30140799a4e35cc03c8185226e1de424d83e91aea471468b40799ae6022c0008079022f063416e8475245a2f7c0e9915f0656045c07b83bd127901e60a884a3210a022c0008185226e1de40d6849b031a0b741f48d75146614f412d82551abe01e43ac4185835e0b7a0adc2e905bd02b60538046800300040f080ac800302b40178229030a37e41258085030a130472f8001030a02b47738121008a0cec0ad8a2a849706146a982ab0159061605681e102ba02b430c802f094642141e2800104960614045831c8497061405682ab1a0906160008185015a00bc1148619005e128c842815d078a092c735824b008a138477e424b811608e20c2c0ad005e0614114c59505cd06160c28001015a08a470f80bd0556387c69484090a3108a60c28001015a00bc0908229049602b411b858500020484022802f015e35cc2048a2a830b0614000828d01590aae057802e851b00bc17f8e7a830b02b401780af0309092e212843b06763bf20c2c0ad000204841148619005e11fc251808305aa153c2a8804502ba092c0c28d7314560e946af4229805e128c30c82aa800300041148c7c848f38246f4886d1bb908a605680b5005d07866c7802e8003000405680b7005d056e2c28425046d0006056802f08fe00042c7896f1b5e114c663802f08fe25bc229822909461864178876b192a32140ad88a90a7a0e9c6304001815a00bc170831b060608dc2c2800103c23fec73541e1810a02b40be88a90ed607847fd8efc83c33d3c2c2802f08fe128c30c81ad20660a34154853d048e0b540418f9308ed00061778001005e11fc2518619192a336c45481ad21921dac642828d0106078218dc2e1015a013c01780b505dd0c0e229843b198d0ba605a8c6085cf114411b42e1815a06bc01742c39ae63f2c69341af816a0ba2056c1af015a0b5a0d7c0ad058606bc094913b08a22384043876b05c23b5a161c0ad05860b5e05b812885870b5c0d780ad11c2021c3b58f4f1dce44dc72f41af815a04a40d3c0af1aa502b618f831b034e0b5c04580ad227623146ff84810852023468440ad86360c7c0d382d7066202b46ba8593236210a417383030586036c0d74331863e0c6c0d382d706720cc4045913b0e4e023219cc31f05da0c6a198cd2b0242163c89d83031ac50c7e0d38e0b06360b5c0d380af063e02dc0228f1f09c239f218fc1a71ae90c6e0d3814e85cb2ef4046839906690b0e25584290585069e0d382e505ae022c18d913b063b02342148dfc86370b9418e81a705ae163c255913b118a11442408b751a0210a4178813106061fa408e8f6107f60c6c67e431d834e042a18dc4dd0f7a0f9a0d3c29f034d0c5e2288609020a180a188c1bf0cad082e22888c5227612ac6af8b8308520bc4098830304161fa408e87bd07f613741f341a785ca0b5c18880b705da155431d8d272276069c6af431185ca155416b863b02a244ec02981a7061702ac05f41a78852125c0908deb1a1e1d943b181a70dae3d3c3f883fd07f6287c83782250b4e0d72181c4ab085242e4161876285cb0a7c1728303015e3412183c5d504490c0e14f830305ca0c160578d7285572dac1554303853e0b5c17280b705ff02bc17f8d17081211ba17fc15d1a4e0e6419d84291abd0b9614f810b05ca0bde055815085cb051c16b815d00c60b94212842900a6129c2f1908102f21b5413483150f2a165c0a586210c3e24f436c806d0bfd0b9619d80be85af0b9416b8cdc85e3114417042e7918a118c173866e85cb0a7c17242ef992a138466d42ed890223120adc0bd02e2068c0ad42e585ca0b5c174c0af18c10b9e2c784a321ba109417042e5808e0b5e05a82d685c3163c251896f08c6119417042d785ae0b8e14f814e85af02d416b42e1809e125c7a787f1203a287c0d082a906ad09760a3900d011d082605e817104b907f60fe820885bf011c16bc0a702a107d601784a303e90b4e23e8b5c859f19fc90241f98892128c23e84c70bc607e2161d0dd08ea2daa105c46500f2357c1fe84970fd21b5c3f8820b1f420892160c46502550ad633f8c7e855b012411d429185c20b52146c49b1e9e1ff4049856b05521c44123424b8c3200bc251908508fe365412582030d66408a09cd01d1e01033e38d84650946)) (q (ReplayFast.packedGroup 6 0x1554067c00502910326062849d00ea03243bd88bd055e0312064c3eb0c4a01d402287670fda0b5c85c842913560fec09280d501b61d4c19791550d4a087a062c0b70131030e23f90090b8620fa05ccf81010d026600180de80f3000c66f4075816202dc023407383ce04cc0ba405b824e06d201dc13b01c2041c02d400f85360a5400740038002000c01d859505a500ee017803b029d018614b801080770a7c01d40498e2e01d422589f9009204142db404980ea3ccc4fc9250807b1404124403b82a202ac00140398a9a48d2016c59f02a1000e0168001000607a401782e2805b000400181e90002000c03a815103be3d2a001c001000621240168039094600ec3398075009208ea01cc0390006000403a80b5005a212473d8de9192a33ec70f803d00f239f201ec29f005900e6001802d007a000423e84470946131c2c280b5109200e471d8e0919b6068c090828901d9012630c9085009100f6041800108fa111c25184c70b0a01d4424829f00c201cc61c803d1e3d01ce000849b035a098c0908bb51c1618641564061810601d405a847d09462da401e8cdc8073000405a8849093606b41038c7d09c2013c0fc8cc6805b00b401c8002807b18647ce80490a9e15441068580807302bc693402d8002000c424802d007200ee05784088073000c0008849016a02bc01c8d72805b000c18281ad0936022c016816f05ba00040018849088e11f425180b5015e131c6828b8718c204844d780450ef61d9c033803b007a26040308d750c32012201ec0830079018601f91108077098422385810a3e1822016c0010006020c223847d094600b401d8d73187230dc61a87c1007b139c275893d18220b5201dc001109202bc01cc1ad093634146bc8c610b160484131402d816a000e05f8147000600b40178001035a00ec01e8119007100f6276803d018e01840b781ed01f607540a782f3054a0042030c1ad0073126c01c403b805a000c01d811f011e3f1c02982a5244a09ec008403b800200b4001819b03dd00b605f8147000600b401781f7035a126c0be8039840e011a016c0bf0006042c0a384e1009e09e2001c001000640840a8400385be054405f800100c6000c04c825f0ef21e6c12e810a80070004016859f03aa000421a8c3509ba042c0b18147024205fc01c9137000601ca016c0bf005a00bc000859f03aa042c0a781470676109448a82a3002100b60858053028e08240474001800202dc094803b2276000405b802d00c20114031802f07d200ec253808b053e05740f281690bc60b94134809b045a1e52030c02f000200b404280b102f50006030803b00020574044c4a708761b5488085e318ee09a400c800d02f20aec3ca88fd127a2d6c07186d90a2a17fc35d80f880c301840459213005901867fd803a80a30604103403b82ba00ec017845108fe44cc2ca84a31b1e18640168001011602d403c805112f201841cf8ed7197a125c103406192f2021c3b587710f5a02e47a7804f16d609641398c9680a300bc228847f2266165430c84a3210a363c1a4823b040608440fa84e90bde17ac0ff806d0a6e1954061403b80a202dc0ae808b00020144044803b118a033c23284630b1e23ac17580c908a2128c016808500da018406285050cae15e44d18533022a1c5c36c86950e0e1ef42ef865d06da0b1c16486030afa03c4077837d074221a2036c13702863f5c15b8a2680c3231406784650b1e0bac22884a303963ccc0fd83170e2e045c8eb806c8077128c2c788c508c60c4406380cf08ca23ac1758451016a3ccc18b80fd022e181c2f285df1fae01840368ccd0e2e0d3c01d82db03f6057c07941178db617ac5fb40b99d8e3c0c77e81b11cd502260448ee9053e00b2044c051005a02d4044808b011a02dc14f83091d9a021c3b587711e9e1eb405c8429203a085c67140b99cda3c140d88f08811300b4000805102ba02d4045808d016e128c04480b9051e021c3b58f4f022e0ac4671411784be10a47824089811204c205cc117210a02e2098c2a502273a8c2148ca48173031c08b8363031a02e439086590eba177c7eb80f7064e1a5434b85bf09d2092205cc35f06660592044c15d016e11442518085011609f400e90c12456169404484dd07fe1dd43f48e451e9e097c17c408985e600ec11f82210702246c11e81371fae0adc1ee82cc80a300b40a9802d011601440588129053e0cd40464051805a04c4089815d005a0004045808d084a02e40ea8051054e0cd2028c27d2456032425587bd028247840cf805117da1a5449e87170cbe0aec0444113805a00040898131853e04d2089c08b011a044c14f83348227022c13e808d084a48ac05c81d502621ef401d815d02824784637819f0036010c5f6815b03da021c7e1876b03423d3c8fa809110de0aa432d8597022617ac121415b810a07f40f98fc28263022c24b8200817309f404290ef0036478405c403582de13743ba402d805a02dc01a411f805e053a01ac2f7005b00b40d38034803b031c01d818d05e6461c8368255003a148410a4035825200b601681e1006902260a0803b04fe3de4137907c806b00b40ad8089006a02bc0a74035806a000405780bf227602bc02980af0aaa0344056c429092e023c0d18a770eb2343c3bc877b0b52047c36b8182806b000489d854d1fde41540df81c5018e) (ReplayFast.packedGroup 6 0x12842c7896f08c601bc4838503109a01848398579038a1c7c2db868b190101be282810d0cad019e22880c28067183401940158f92140c02681cb002a1e7a021c779055e127445e804280ab04847fe914e8087184c157849d0ef2211c04890150126010c02a81a1094a140c21191f700cd014614a81d4809b129436a91f8804f116c29e910f0ca1008624e806f0129007e21d8a3680030004026801f1b1e0134023804500ee009c24e804d003e057403a8021088202fc7e2808f012e0144129407580ee0004045897500a608e40944067894a0afa028c1d503420142000c04d003e000404582e3053e33747058c3d1882212477482391dfe018603084631189009e00180670132013400f84a1004e05742288271118a118c780806188a2163c25085030322488c0304067809a007c04c81e900ce022c11c8eea80cf013466f40618a063eb48fc8fd723a1013600180b501be02d4030804d016a0004085808f0282461c0f7404d816a127402680b104f6489402980bf009e3f12026c0b500ed00d6079803501f100c62e1828308a600c44a688d90d363d1c30d888a803f0a7c03380b700f201f471e808b00ea01e40638239011a019c026849d010a3c7c73e8eff035a127c1038309003a007a067c18d245a2f7c34b81d306520e5a063c067011a212403c8ee8811b01e4000828a80f3019c03c8401109200046c3407980ce02dc033807908fe01d4026849d01a2036c0d6820702de02347d980c701a9023603c808d00020a5c1878df0811b019c067807902ba11fc045836301920a5c5f8808d01ca044a06dc06700f2022c06d80e30192445a072c0e5007b13a401e40e380020a5c1878de081b7000406d829b1bc5036e03c806700ea01347c080c708fe021c0b780d581aa11b423a81aa81ab11fc31986351f7a154465540d1819e035403c83e900ea013424e80010116184c14b89290ef21f4429e80d104aa2f4a068c30f1be501e60338075009a127403c80b701a2035614d8eca81a3021409f897f040d01e603e8e3b00ce02dc03a804d093a04fc103807900fa387c6f28fbe819f01f47138f41061e428a064c2d104aa11ac00e407d80ea01347c0807500ce013403e90ad016e084c73d407d80ce01f4424814d016e0bec043407d829a01e60338001016e091a033c07700ce0044152814f12ea019c00882a5019e053a03bc0010215019e000810b028e019c03a804d00ee23941714077893a023c84e85430f023fc40944067828e019c0f7800102160b44030406783be058c000810b00ea0114026849d011602fc89b81ad0ef61d9c02881d506c60a5c008825520da461c2a784ef023a1a5403382230fc501d60238cdb00ea01dc045807900fa21b46428cc7093e33840d48cb5003a300203ecc9500f301dc663829f1a0e337203bc29f19ba02dc03b877919b61db403c8c9510da32141878c0080f3325490e808680ef40540264075800231f2026c0790006009c0458c451e42311c24d804d1cfe06b443682071c7e0a5c14f807d1d663c941328254809b02dc06f40279c1a000600080c901aa1322000c02701aa000421d8cb70192336c000840d00060344045802701aa10ec03b80c9011a055c3fc849f2012161403a849d11521dac7a790f70ee21eb411a817d035a138481981eb009a2d9c15981230c8501de001807701aa032465e40d181aa01e4064c00300ea048402288a90ede1d9c033817d0ed63d3c7a68919004e000421d849f0192140c2c790c500ba017c06880db01c6118c23e8579079a03b436d89c70e3d03b621d826120e6182426e85a50eea3baa071c58f1b5d036e2c78cc11c7d0346013800300ea000421d817d093a081c0d0896f08c60642064c00300ea22a43b58f4f1252000c7908003008a138403a4077804e11f4000807504ae02d40f48daf0b0a30040be8045024228ac5e94075819201d473f8027000210ec6c7829700ea03447258e7b0b860abc13e8725219e099c03b9059073a21d203bc0751c3e02f403b40018002009c06d8075011639ac11c8e5f12d6445a06dc00101aa01d464a40c980ea315a000c001004e111c064802703c60002064c0db1dfa06b401380c9093a05f410380b5198d036e09780db053e3c7a06dc12f0002009c2008bd28193032406d804f0006138479040db80063c02064c02703d2000606480db00023baa06dc0db01923b5a06ac0b5004d0326064922f11521dac7a783f50002009c05a83368193076c06488a90ed63d3c80a80d511521dbc3b380271dfa163c2509009016a10946f58cc681ab0324454876b1e9e0abc81940c991521dac7a783f5000203240d6813881930fd400080271b1e3c82013c00301be038c013407780ea05dc7d58e1e8067198c4fa402783de01d403b83a900ea032408d83e901aa00cc80c813b0c26117470f8297053e009c187815880ef01d403b8297004d01de03a80d50066115420680ed00620a1c001824300ee088c2f4860281db01d42e181dc81c7038c454876b1e9e03541579033028e406402340e391521dac7a7901500a5036e157827481ab01d4042808b196503260ae82e303be3cd2062c44b08da11947f584050dda0c3205cc4e718f101d605b829f00ea0a5c0a786e3002101d603a80b705c501d606280b700ea032406a80db028e06dc0bb80b881b702dc02940d5816e))) (q (q (ReplayFast.packedGroup 6 0xc9418a802f0e0e00340a5870d0d6a1adc034403f802e052201ec0010a4e028428d824906aa005c010815d095e00cc0a586d9127a00dc32f871900d9001e000800702d100de0008695127a177c4f8403380020c6419281bd00ad00c600081bd019500b6000867700ad00ae0298000804f000405f811101bd0086000804b026608c40c4401f80e6000200ec0711fd1005e0528000801700040e1854d02da12b448581cf04ee08741b340098102000600b80210012002c0ae80af008e2124013800304720104030849f016e00c4000804f010e0a9485680510056007402640178002013c00580210012057405780471092009c00182390082018404480330c1a00b424c849f016e11441f4876b22a21f3c026853d019e0a9c0214001802e170c02f8001008d005e004800b00be011c05b80311b1e005c3b58087215a014400080c90099005e004815d0042017c023800b1092009c001823900820174019847f0c26363c01680370e26126424f80b7006211441f491510f9e013429e8083007a033c0d282d500863ea41ea86d909de182416580168017002c00481e90016009c01f801f008d00fe0058055000601bc0188045245e44ec020401f85da0022005c00b003e0114016803f0006002405780b70732011c01b8031009a162c090894880bb18641e2403f808200fc0138003001208e40578046801700fc016802700be011c0228079000200dc02f8047000600cc00582390081002e004847f00ba36bc0188585024205f4454800b0ee201343d681f107aa0c3c0214079853e013a01fc03f00be011a01fc009007e25ac03c403f801211f42239125007e00ac1508043054a040c027407980560a940274077887e19ba02ac00903d205742c784a1000602bc0238451118a01542318907047201040308503109a3d4c2bc83cd1f9a1b6c83980d30e3d01d616c87be80ab0154625406f814602dc004406b830e0522033c3bb071a08ba029c0df0266014a031c09f00bf02bc004405d8b2a36ba02ac47d004d012e8bb804a8003000491d405180023962027c0011b8d01360008d90808f0004679404580023622021c0011b5901060008dbc806f00046e5403380023722018c0011b3500b60008dc4805700046d24027800236ca010c0011749007e0008ba0803700140a24017961e2c0c1fb8b04802b00ac14b8192802300440ce817701cd0046008819902e203aa008c17702e60272004c0010011002e38984990b1634ca003c13b02220382001c0010006028405a80088007000463880a5008d00060018001000e037c0578d76800f000400580071abe00040108d730006054405b843b218a005c00685030b1e12845c38b830116312c0f48463109a15e41e6804d002a1b6c03740078002006c69c801118c205440108d730b1e12840038451189607a42318d5308520d8200dc001055e00446308151004235cc2c784a1000e183424e845112d6354c45e83e90ef21dfc03387d11056357c00f85030baa009a008c001016a0542005c0af0016075414e8006801702bc18580010016018c05482de801700cc04581d7001601040c7849d0042001c00080af028e077c016854d02520abc0218299117a1b5c008877b006e1d9c018842900a63d4c129801b00be01740e28280806308ac6f5810a8017002c057808e801700c40278033006e0084003804504a21de43bd8767015e051c005848502520fa413e8051021602b4877837300a501463c380bd02e2413402a400b8f361e1c0228037034619e47d7810b02de02f402a87610432002a027c0af002100ce057804680630a640034021806202bc0104031804200c405f80a7008e44dc3bf882b000e000c06f82af00660522018c0ab004301ac0108007000600046bb80310cc635e2018c00118c200c400380031aee126c02782af13a1013e0008003092a35da018c001109e1e0489b80b71a4d00860038003000235dc306849b0166349c6bc81ad0b16198c38980211abe43d406b85d509e61922010c001000e000c6bb8d790166349c3898663035a013c1578020800f00c405780011aea00c405b803108fe000405a8c61008a014416180751092354c22880071b5e019c6af40078062000405a8c61008a0144161800700ea21246a984510efa20a46938d73035a000c6bb849d1706022c2c284bf1af216743898d170ad614f40d78d5f019e08ca03ac003000235dc69380511ae606b401880b518c20114161877d10521dfc415849d170e2e0c23f8d050242122c2128f351aa610a46af849f1b5e35e42c287130ad615b422d84f308360abc8f740519b1e00c60358003000e053c06f816303be029c023804500621de43dd80511812042c7b8812907d2086c30982af20260a4c05d80bd06b2023c0c7813d02d500c60538047000624a406f4007806201dc0a7800700d700040a84007800e0754604806a800f000416f80ab0006037c157849d008a02443bc87bb0f363ec40b780bf00d6168404781a3000d01ae04580031f6201fc136400786b60abc3098006806301dc057803080cf1dec3fa804f092e10a420a906f0baa13cc3bc877b0dae1d9c7dc806b023a01d2018c0011aea000c0008d770b86363c01880670d361c948678d7318c2161430e89051af2083c1878d1680ef004400080af1a7101d6299826109ba0404301406f88a2) (ReplayFast.packedGroup 5 0x18ec015401182e601da006c001201e005c015800b8002005c010815d057a0074005810f13e217940e3400b8002005c0ae8021003a004c15e82450016071c13b8059049a21ec2f28025001a3f2415a8db0801b000415e80170042057400e800b038e179413b861f0c42004c0948245000e000c34a86d90c0e180421285a5053e0a3c197400b8002187c310847508ca005c0ae8021003a004c094900f057a09142568003064a0c8c38d919703920064006885b0b0611e427f85110a16144c34a800b0c120b2c13e83cf06d60054008820501f100460008129000e021400180a10022065c0a4832102aa18a419a4015800e0214001801501fe0e5401180f701ea00440fb877501ba290a005c009025200840ae8007010a000c2d280750d7600d4008819700160522009c0010026465c087800d16f9004e00082bd095a071c13b80570652016443d812b00262df200ec001050a0af4166801707c207bc003400b875a407c0e88ab4800f0004052806302a1000e00080a30012000400b8003095a070c2a68007005e0af404f884b22f600640b3801d091209ac033801f00161c6c01c835f0b061c3428980fe803f005c014401d8002070c15e884b001a05742a684ad121600cc05c80c50cbe043c02440078002000c807801c8007005c2cb80630006007c00380e90291007e00b8003007d003e03d8000800700040318003002e0574257802f057a04b40198109001e196c2f2801f004d00a60b0829f0325009e000815d0cee0cb41ee83bb22fa0c4a00fc01707c207540f7829d0375003e0008009002e057415e812d095e00cc0178a0b0782007c799802907c20d0c24481d5001e1724120401d802e00aa001c0170006051a003c001002e05140ae803b000e3cdc22090ab0a0e00142f385c1004e0072001c001002e00842cb815d000644e479b84412156141c2f380270e460cb436d806a804f00040ae831505720fe2001c0170292005c010803d0722165c0ae80e90006061c1bd887f059e409c3728037064a1ad429a40038002005c010815d0db2000c3da80270e3a1c8401b81c10d1e0332013c7b50db6005c01085510062270c015801f80021bb40ae84af13e21c642f2802c8007002400086d9002e165c07483910006103c225809f0912007c11384af00a5007e06c838a8007000400b8597072200f402080e90006019456785f3013e0b1c32d8027003d01065248a450e6e292a01ec001002e00f415e802b0002005c2cb803d057a0f2c22090ab0a3601aa01fc001029e027c013403d8002005c050803f0082146c01e852f215600aa020c0010722165c1bd818705ea409c43f86e51096)) (q (ReplayFast.packedGroup 2 0x214001863b0222004c00680090022026a004c001001210d400182fd0a0244b42548017001e057424181b30b820a4431740118002001c009800d225a021400b8111002205a2006c001002e001c04281110006003400a81690022026a00ac017001a006c00b80150006023a00ac0070023184c0084013802e) (q (ReplayFast.packedGroup 1 0x400180170aaa001c0ac802f00b6002400280c0800f001c3128c570007005c006802f0006037a006c00d002e053a006c29f000d000e0008017000e) (ReplayFast.packedGroup 0 0x80a30002005c00180050276002c807805a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32009 : (runProg 6 (evenMask 217) (s32009,get4 s32009 0) p32009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h24 h38 h46 h52 h72 h85 h88 h108 h110 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32009 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,(R Z4660 u120 120),Z813,Z813⟩,⟨Z1755,Z6521,Z1755,Z1755⟩,⟨(R (R u116 Z2695 116) u120 120),Z7263,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4066,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1030 116),Z5128,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1935 101),Z6769,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7478 u46 46) u110 110) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4250,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1357,(R Z5713 u120 120),Z1357,Z1357⟩,⟨(R u108 Z2198 108),Z6908,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3184 u46 46),(R (R Z7785 u46 46) u110 110),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z685,Z4486,Z685,Z685⟩,⟨Z1516,(R (R Z6077 u46 46) u110 110),Z1516,Z1516⟩,⟨Z2433,Z7034,Z2433,Z2433⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z859 65),(R Z4696 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,(R (R Z6580 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u101 Z2740 101),(R (R Z7314 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4108 u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u22 Z1112 22),Z5165,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1986 101),Z6797,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2952 57),Z7529,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z576,(R Z4298 u120 120),Z576,Z576⟩,⟨(R u91 Z1385 91),Z5767,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z6936,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3260 u128 128),(R (R Z7835 u46 46) u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R Z1548 u86 86),(R (R Z6146 u46 46) u110 110),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2529 121),Z7084,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,⟨(R Z931 u86 86),Z4732,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6664 u46 46) u110 110),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2813,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2813,Z2813⟩⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1194,Z5276,Z1194,Z1194⟩,⟨(R u72 Z2050 72),Z6845,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7691 u46 46) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4398,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1404 27),(R Z5849 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2290 37),(R Z6958 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3278⟩,⟨⟨Z764,Z4556,Z764,Z764⟩,⟨(R u91 Z1586 91),(R (R Z6269 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),Z7142,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3539⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z989,(R Z5084 u120 120),Z989,Z989⟩,⟨(R u101 Z1890 101),(R (R Z6725 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2857 u120 120),Z7448,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z480 u2 2),Z4182,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1307,Z5569,Z1307,Z1307⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R (R Z6873 u46 46) u110 110) u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z3112 57),(R (R Z7742 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z4442,Z656,Z656⟩,⟨Z1477,Z5998,Z1477,Z1477⟩,⟨Z2395,Z7004,Z2395,Z2395⟩,Z3341⟩,⟨⟨Z784,Z4610,Z784,Z784⟩,⟨(R u88 Z1643 88),Z6362,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 Z2623 116),Z7188,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u72 Z817 72),Z4668,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1762,Z6538,Z1762,Z1762⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7278 u46 46) u110 110),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z298 u86 86),Z4080,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u116 Z1035 116),(R Z5134 u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1957 u110 110),Z6776,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2939 121),Z7486,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1366 27),Z5735,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2222,Z6914,Z2222,Z2222⟩,⟨(R Z3206 u128 128),(R Z7795 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z700,(R Z4500 u120 120),Z700,Z700⟩,⟨(R u22 Z1520 22),Z6081,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2444,(R (R Z7047 u46 46) u110 110),Z2444,Z2444⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨Z1822,(R (R Z6606 u46 46) u110 110),Z1822,Z1822⟩,⟨(R u22 Z2766 22),Z7357,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u72 Z392 72),Z4118,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1148,(R Z5174 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1997 101),Z6803,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2956 57),Z7541,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z587 u44 44),Z4306,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1390 91),Z5782,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2266 108),Z6941,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3266,(R (R (R Z7842 u46 46) u110 110) u128 128),Z3266,Z3266⟩⟩,⟨⟨Z731,Z4532,Z731,Z731⟩,⟨(R Z1552 u86 86),(R Z6166 u128 128),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2558,Z7118,Z2558,Z2558⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3822,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z935 u86 86),(R Z5038 u120 120),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u116 Z1856 116),(R (R (R Z6669 u46 46) u110 110) u128 128),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2827,Z7403,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5355,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2064,Z6851,Z2064,Z2064⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7706 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4410,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),(R Z5869 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z6989,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3282⟩,⟨⟨Z770,(R Z4574 u120 120),Z770,Z770⟩,⟨(R u91 Z1596 91),Z6293,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2583 116),(R (R Z7161 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3863,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5106,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1894 101),Z6731,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2873,Z7453,Z2873,Z2873⟩⟩,⟨⟨Z497,Z4190,Z497,Z497⟩,⟨Z1330,(R Z5594 u120 120),Z1330,Z1330⟩,⟨(R u108 Z2147 108),Z6886,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3137 121),(R (R Z7756 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z668,Z4450,Z668,Z668⟩,⟨Z1496,(R (R Z6008 u46 46) u110 110),Z1496,Z1496⟩,⟨Z2404,(R (R Z7010 u46 46) u110 110),Z2404,Z2404⟩,Z3359⟩,⟨⟨(R Z798 u8 8),Z4618,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6370,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,(R (R Z7196 u46 46) u110 110),Z2646,Z2646⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z821 72),(R Z4680 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1786,Z6550,Z1786,Z1786⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7284,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4088,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5138,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u37 Z1961 37),Z6784,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),Z7513,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4274,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z5747 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),Z6918,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3211,(R (R Z7806 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z709,Z4508,Z709,Z709⟩,⟨Z1532,Z6093,Z1532,Z1532⟩,⟨(R u108 Z2468 108),(R (R Z7062 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z894 22),(R Z4716 u120 120),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6620,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7365,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4126,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨Z2011,Z6830,Z2011,Z2011⟩,⟨(R u121 Z2976 121),(R (R Z7554 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4370,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1396 27),(R Z5798 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6948,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3270⟩,⟨⟨Z742,(R Z4540 u120 120),Z742,Z742⟩,⟨(R u27 Z1559 27),(R (R Z6210 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u52 52),Z7126,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z5065,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6712 u128 128),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2832,Z7409,Z2832,Z2832⟩⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5369 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2076 57),(R (R Z6857 u46 46) u110 110),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z7722 u46 46) u110 110) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z621,Z4418,Z621,Z621⟩,⟨(R u91 Z1428 91),Z5899,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z6993,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3319⟩,⟨⟨Z774,Z4582,Z774,Z774⟩,⟨Z1606,Z6305,Z1606,Z1606⟩,⟨Z2587,Z7170,Z2587,Z2587⟩,Z3577⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,⟨Z1018,Z5112,Z1018,Z1018⟩,⟨(R u101 Z1898 101),(R (R Z6742 u46 46) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2920 57),(R (R Z7462 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z505,Z4222,Z505,Z505⟩,⟨Z1347,Z5640,Z1347,Z1347⟩,⟨(R Z2168 u110 110),Z6893,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3144 121),(R Z7762 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z672,Z4460,Z672,Z672⟩,⟨(R u22 Z1502 22),(R Z6026 u128 128),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2418,(R Z7015 u128 128),Z2418,Z2418⟩,Z3376⟩,⟨⟨(R Z803 u8 8),(R Z4634 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6380 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2681 116),(R (R Z7209 u46 46) u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z830,Z4688,Z830,Z830⟩,⟨Z1811,Z6572,Z1811,Z1811⟩,⟨(R u101 Z2729 101),Z7293,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z334 72),Z4096,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5155,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1972 37),Z6790,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2947 57),Z7522,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4282,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5751,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),Z6927,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3252,(R Z7811 u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z720 u110 110),Z4516,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1539,Z6114,Z1539,Z1539⟩,⟨Z2488,Z7074,Z2488,Z2488⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z918,Z4724,Z918,Z918⟩,⟨Z1848,(R (R Z6656 u46 46) u110 110),Z1848,Z1848⟩,⟨(R (R Z2805 u86 86) u120 120),Z7374,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z401 72),Z4138,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u88 Z1182 88),(R Z5189 u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6839,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),Z7559,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4386,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1400 27),Z5842,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),(R (R Z6953 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3274⟩,⟨⟨Z757,Z4548,Z757,Z757⟩,⟨(R u27 Z1570 27),Z6223,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,(R Z7136 u128 128),Z2573,Z2573⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z5072,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),Z6717,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2853 u120 120),Z7441,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z471,(R Z4174 u120 120),Z471,Z471⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5412 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),(R Z6862 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7736,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z639 u5 5),Z4432,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨Z2386,Z6999,Z2386,Z2386⟩,Z3331⟩,⟨⟨Z778,Z4590,Z778,Z778⟩,⟨(R Z1627 u24 24),(R (R Z6326 u46 46) u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2616 u52 52),Z7178,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3883,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u88 Z1026 88),Z5116,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1903 101),Z6750,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2930 121),(R Z7467 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z509,(R Z4238 u120 120),Z509,Z509⟩,⟨Z1353,(R Z5689 u120 120),Z1353,Z1353⟩,⟨(R Z2193 u44 44),(R Z6900 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,Z7773,Z3158,Z3158⟩⟩,⟨⟨Z677,Z4470,Z677,Z677⟩,⟨(R u22 Z1508 22),Z6059,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2429,(R (R (R Z7026 u46 46) u110 110) u128 128),Z2429,Z2429⟩,Z3384⟩,⟨⟨(R u72 Z808 72),Z4646,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1733 u38 38),Z6394,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2688 116),(R (R Z7251 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u72 Z814 72),Z4662,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1759,Z6523,Z1759,Z1759⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7266 u46 46) u110 110),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4070,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1031 116),Z5129,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1937 101),Z6771,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2935 121),Z7480,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1358,Z5716,Z1358,Z1358⟩,⟨(R u108 Z2201 108),Z6909,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3193,(R (R (R Z7786 u46 46) u110 110) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z688,Z4488,Z688,Z688⟩,⟨(R u22 Z1517 22),(R (R Z6078 u46 46) u110 110),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2434,(R Z7035 u128 128),Z2434,Z2434⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z866 65),Z4698,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z6594,Z1817,Z1817⟩,⟨(R Z2748 u85 85),Z7315,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4110,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u22 Z1113 22),(R Z5168 u120 120),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1987 101),Z6798,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2953 57),(R (R Z7533 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z577,(R Z4300 u120 120),Z577,Z577⟩,⟨(R u91 Z1387 91),(R Z5770 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2263 108),Z6937,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3262 u128 128),(R (R (R Z7836 u46 46) u110 110) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z726,Z4526,Z726,Z726⟩,⟨Z1549,(R (R Z6147 u46 46) u110 110),Z1549,Z1549⟩,⟨Z2537,Z7085,Z2537,Z2537⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,⟨(R Z932 u86 86),Z4915,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u108 Z1853 108),(R (R Z6665 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2815,(R Z7396 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,⟨(R Z1200 u85 85),(R Z5294 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2052 72),(R Z6847 u128 128),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7694,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4400,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z5850,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),Z6982,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3279⟩,⟨⟨Z765,Z4562,Z765,Z765⟩,⟨(R u91 Z1590 91),(R (R Z6270 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2580 116),(R (R Z7146 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z992,Z5086,Z992,Z992⟩,⟨(R u101 Z1891 101),Z6726,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2861,Z7450,Z2861,Z2861⟩⟩,⟨⟨(R Z481 u2 2),Z4184,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1324,Z5571,Z1324,Z1324⟩,⟨(R (R Z2140 u44 44) u46 46),Z6875,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z3123 57),Z7745,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z657,Z4444,Z657,Z657⟩,⟨Z1483,(R (R Z6005 u46 46) u110 110),Z1483,Z1483⟩,⟨Z2398,Z7006,Z2398,Z2398⟩,Z3351⟩,⟨⟨Z789,Z4612,Z789,Z789⟩,⟨(R u88 Z1646 88),Z6364,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2626 116),Z7191,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3691,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u72 Z818 72),Z4670,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1763,Z6540,Z1763,Z1763⟩,⟨Z2700,(R (R Z7280 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨Z300,Z4082,Z300,Z300⟩,⟨(R u22 (R u21 Z1043 21) 22),Z5135,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨Z1958,Z6779,Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R Z7487 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4266,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1367 27),Z5736,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2250 108),Z6915,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7796 u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z702,Z4502,Z702,Z702⟩,⟨Z1527,Z6082,Z1527,Z1527⟩,⟨Z2445,Z7050,Z2445,Z2445⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z884 22),(R Z4710 u120 120),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1825,(R (R Z6608 u46 46) u110 110),Z1825,Z1825⟩,⟨(R u22 Z2768 22),Z7359,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4120,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u21 Z1160 21),Z5175,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1998 101),Z6804,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2973 121),Z7543,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4308,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1392 91),(R Z5783 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),Z6943,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3267,Z7846,Z3267,Z3267⟩⟩,⟨⟨Z732,Z4534,Z732,Z732⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨Z2560,Z7119,Z2560,Z2560⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z5041,Z936,Z936⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2829,(R (R Z7405 u46 46) u110 110),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5356,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u57 Z2067 57),Z6853,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7718 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z612,Z4412,Z612,Z612⟩,⟨(R u91 Z1425 91),(R Z5870 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),Z6990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3283⟩,⟨⟨Z771,(R Z4576 u120 120),Z771,Z771⟩,⟨(R u91 Z1597 91),Z6294,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R (R (R Z7162 u46 46) u110 110) u128 128),Z2584,Z2584⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3866,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R Z1012 u24 24) u52 52),Z5107,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1895 101),Z6733,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7455 u46 46) u110 110),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z499,Z4202,Z499,Z499⟩,⟨Z1331,Z5602,Z1331,Z1331⟩,⟨(R u108 Z2157 108),Z6887,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R (R Z7757 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z669,(R Z4454 u120 120),Z669,Z669⟩,⟨(R Z1498 u85 85),Z6010,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,Z7011,Z2406,Z2406⟩,Z3372⟩,⟨⟨(R Z799 u8 8),Z4620,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6377 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2675 116),Z7204,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,Z4682,Z822,Z822⟩,⟨Z1787,Z6552,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7290,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4090,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5144 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1962 37),Z6785,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2944 121),(R (R Z7516 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4276,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z5748 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),Z6922,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3219,(R (R (R Z7807 u46 46) u110 110) u128 128),Z3219,Z3219⟩⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨Z1533,Z6094,Z1533,Z1533⟩,⟨Z2470,Z7068,Z2470,Z2470⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z896 22),(R Z4718 u120 120),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1845,Z6624,Z1845,Z1845⟩,⟨(R (R Z2802 u86 86) u120 120),Z7368,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z397 72),Z4128,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1168,(R Z5183 u120 120),Z1168,Z1168⟩,⟨Z2028,Z6831,Z2028,Z2028⟩,⟨(R u121 Z2977 121),(R (R Z7555 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z592,Z4378,Z592,Z592⟩,⟨(R u27 Z1397 27),(R Z5812 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z6949,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3271⟩,⟨⟨Z744,Z4542,Z744,Z744⟩,⟨(R u27 Z1560 27),(R (R Z6211 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2568 116),(R (R Z7131 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1862 108),Z6714,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2847,(R Z7410 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z460,Z4168,Z460,Z460⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5381,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2080 57),Z6858,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z3074 u52 52),(R Z7731 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z622,Z4426,Z622,Z622⟩,⟨(R u91 Z1429 91),(R (R Z5930 u46 46) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2325 u110 110),(R (R Z6995 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3321⟩,⟨⟨Z775,Z4584,Z775,Z775⟩,⟨Z1616,Z6307,Z1616,Z1616⟩,⟨Z2592,(R Z7171 u128 128),Z2592,Z2592⟩,Z3578⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3876,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u116 Z1019 116),Z5113,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1899 101),Z6743,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2924 57),Z7463,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z506,Z4224,Z506,Z506⟩,⟨Z1350,Z5642,Z1350,Z1350⟩,⟨Z2170,(R (R Z6895 u46 46) u110 110),Z2170,Z2170⟩,⟨(R u121 Z3149 121),Z7766,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z673,Z4464,Z673,Z673⟩,⟨Z1504,(R Z6028 u128 128),Z1504,Z1504⟩,⟨Z2424,(R (R Z7022 u46 46) u110 110),Z2424,Z2424⟩,Z3378⟩,⟨⟨(R u72 Z805 72),(R Z4636 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6389,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2682 116),Z7210,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4690,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1812,(R (R Z6577 u46 46) u110 110),Z1812,Z1812⟩,⟨(R u101 Z2732 101),Z7297,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z335 72),Z4098,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5156,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u37 Z1973 37),(R Z6792 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2949 57),Z7523,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4286,Z560,Z560⟩,⟨(R u91 Z1382 91),Z5752,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z6930,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3257,Z7815,Z3257,Z3257⟩⟩,⟨⟨(R Z721 u110 110),Z4518,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1542,Z6126,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z7076 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4726,Z924,Z924⟩,⟨(R u108 Z1849 108),(R (R Z6661 u46 46) u110 110),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2806,(R (R Z7383 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,⟨(R u88 Z1183 88),Z5190,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6840,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2981 121),(R Z7560 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4388,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),(R Z5843 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6954,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3275⟩,⟨⟨Z760,Z4550,Z760,Z760⟩,⟨(R u91 Z1580 91),Z6233,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z7137,Z2574,Z2574⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z5074,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6721,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2854 u120 120),Z7442,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z472,(R Z4176 u120 120),Z472,Z472⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5414 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R (R Z6869 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7738,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z640 u5 5),Z4434,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),Z5986,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2388,(R Z7000 u128 128),Z2388,Z2388⟩,Z3335⟩,⟨⟨Z780,Z4596,Z780,Z780⟩,⟨(R Z1628 u24 24),(R (R Z6328 u46 46) u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2618 u52 52),Z7180,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4050,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1027 88),Z5117,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1904 101),Z6754,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2931 121),(R (R Z7474 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z510,(R Z4240 u120 120),Z510,Z510⟩,⟨Z1354,Z5690,Z1354,Z1354⟩,⟨(R Z2194 u44 44),Z6902,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3173,(R Z7775 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z679,Z4472,Z679,Z679⟩,⟨(R u22 Z1509 22),Z6064,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2430,Z7028,Z2430,Z2430⟩,Z3385⟩,⟨⟨Z809,Z4648,Z809,Z809⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z6509 u46 46) u110 110),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u116 Z2689 116),Z7254,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z815,Z4664,Z815,Z815⟩,⟨Z1760,Z6524,Z1760,Z1760⟩,⟨(R u116 Z2697 116),Z7267,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,Z4072,Z247,Z247⟩,⟨(R u116 (R u88 Z1033 88) 116),Z5131,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1938 101),(R (R Z6773 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2936 121),Z7481,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4258,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1362 27),Z5724,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2203 108),(R (R Z6911 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3202,Z7788,Z3202,Z3202⟩⟩,⟨⟨(R Z694 u46 46),Z4490,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u22 Z1518 22),(R (R Z6079 u46 46) u110 110),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2435,(R Z7036 u128 128),Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z872 65),Z4704,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1818,Z6596,Z1818,Z1818⟩,⟨Z2753,(R (R Z7347 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4114,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u22 Z1114 22),Z5170,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1995 101),(R (R Z6800 u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2954 57),(R Z7538 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z579,Z4302,Z579,Z579⟩,⟨(R u91 Z1388 91),Z5773,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2264 108),Z6938,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3263,(R (R Z7840 u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨Z728,Z4528,Z728,Z728⟩,⟨(R Z1550 u86 86),(R (R Z6148 u46 46) u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R (R Z7089 u46 46) u110 110),Z2541,Z2541⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z5005,Z933,Z933⟩,⟨(R u116 Z1854 116),(R (R Z6666 u46 46) u110 110),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2819,Z7400,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1232 88),Z5297,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u72 Z2055 72),Z6848,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7695,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4406 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1422 91),Z5851,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2294 37),Z6983,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3280⟩,⟨⟨Z766,Z4564,Z766,Z766⟩,⟨(R u91 Z1591 91),(R (R Z6272 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2581 116),(R (R Z7158 u46 46) u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3568⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1003,Z5103,Z1003,Z1003⟩,⟨(R u101 Z1892 101),Z6729,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2862,Z7451,Z2862,Z2862⟩⟩,⟨⟨(R Z485 u2 2),Z4186,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1328,(R Z5582 u120 120),Z1328,Z1328⟩,⟨(R Z2141 u44 44),(R Z6877 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3132 121),Z7746,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z665,Z4446,Z665,Z665⟩,⟨(R Z1494 u85 85),(R (R Z6006 u46 46) u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3352⟩,⟨⟨Z790,Z4614,Z790,Z790⟩,⟨(R u88 Z1649 88),Z6366,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 Z2627 116),Z7192,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z4672,Z819,Z819⟩,⟨Z1765,(R (R Z6546 u46 46) u110 110),Z1765,Z1765⟩,⟨(R u37 Z2703 37),(R (R Z7281 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4084,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5136,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u37 Z1959 37),Z6782,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R Z7488 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4270,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1368 27),Z5737,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2252 108),(R Z6916 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7803 u46 46) u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z703,Z4504,Z703,Z703⟩,⟨Z1529,Z6084,Z1529,Z1529⟩,⟨Z2455,Z7058,Z2455,Z2455⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R Z4712 u120 120),Z887,Z887⟩,⟨Z1831,Z6612,Z1831,Z1831⟩,⟨(R Z2774 u38 38),Z7360,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z394 72),Z4122,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u21 Z1162 21),Z5176,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),(R Z6805 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2974 121),(R Z7545 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4310,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1393 91),(R Z5785 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z6944,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3268,(R Z7847 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨(R u27 Z1554 27),Z6180,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2561,(R (R Z7122 u46 46) u110 110),Z2561,Z2561⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R Z5053 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z6678,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2830,Z7406,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z5361,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R u57 Z2070 57),Z6854,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7720 u46 46) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z5871 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R Z6991 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3284⟩,⟨⟨Z772,Z4578,Z772,Z772⟩,⟨(R u91 Z1598 91),Z6295,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z7164,Z2585,Z2585⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3868,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1013 u52 52),Z5108,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1896 101),Z6737,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2915 57),Z7458,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z501,Z4210,Z501,Z501⟩,⟨Z1344,Z5616,Z1344,Z1344⟩,⟨(R u108 Z2158 108),Z6891,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z670,(R Z4456 u120 120),Z670,Z670⟩,⟨(R Z1499 u85 85),Z6018,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2407,Z7013,Z2407,Z2407⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z4622,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6378 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2676 116),Z7205,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z823 72),Z4684,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1788,Z6564,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7291 u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z4094,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u22 (R u21 Z1100 21) 22),(R Z5153 u120 120),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u37 Z1970 37),(R (R Z6787 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2945 121),Z7519,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4278,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5749 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),Z6924,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3233,Z7809,Z3233,Z3233⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨Z1536,Z6095,Z1536,Z1536⟩,⟨(R u108 Z2479 108),Z7071,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z898,(R Z4720 u120 120),Z898,Z898⟩,⟨(R u108 Z1846 108),(R (R Z6653 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z7371 u46 46) u110 110),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4134,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1173 u24 24),(R Z5187 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2032 u38 38),(R (R Z6833 u46 46) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2978 121),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z593,Z4382,Z593,Z593⟩,⟨(R u27 Z1398 27),(R Z5813 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z6950,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3272⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨(R u27 Z1564 27),(R (R Z6212 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z7132,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z973 91),(R Z5069 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6715,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2850,Z7435,Z2850,Z2850⟩⟩,⟨⟨Z463,Z4170,Z463,Z463⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5399 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z6860,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7733,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z625,Z4428,Z625,Z625⟩,⟨(R u91 Z1430 91),Z5954,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,Z6996,Z2382,Z2382⟩,Z3326⟩,⟨⟨Z776,Z4586,Z776,Z776⟩,⟨Z1622,Z6308,Z1622,Z1622⟩,⟨Z2594,Z7173,Z2594,Z2594⟩,Z3579⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3879,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u88 Z1021 88),Z5114,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1901 101),Z6748,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2926 57),Z7465,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z507,Z4226,Z507,Z507⟩,⟨Z1351,(R Z5649 u120 120),Z1351,Z1351⟩,⟨Z2181,Z6896,Z2181,Z2181⟩,⟨(R u121 Z3150 121),(R (R Z7770 u46 46) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z674,Z4466,Z674,Z674⟩,⟨(R u22 Z1505 22),Z6034,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2427,(R (R Z7024 u46 46) u110 110),Z2427,Z2427⟩,Z3380⟩,⟨⟨Z806,Z4638,Z806,Z806⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R u116 Z2683 116),Z7212,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4692,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1813,(R (R Z6578 u46 46) u110 110),Z1813,Z1813⟩,⟨(R u101 Z2734 101),Z7299,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z352,Z4102,Z352,Z352⟩,⟨(R u22 (R u21 Z1104 21) 22),(R Z5161 u120 120),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u37 Z1974 37),Z6795,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),(R (R Z7525 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨(R u91 Z1383 91),Z5760,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2260 108),Z6932,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3258 u128 128),(R Z7816 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z722 u110 110),Z4520,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1545,Z6128,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7079,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z4728,Z929,Z929⟩,⟨(R u116 Z1850 116),(R (R Z6662 u46 46) u110 110),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2808,(R (R Z7385 u46 46) u110 110),Z2808,Z2808⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1184 88),Z5191,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6842 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),(R Z7565 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z603,Z4394,Z603,Z603⟩,⟨(R u27 Z1402 27),(R Z5847 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6956,Z2276,Z2276⟩,Z3276⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨(R u91 Z1584 91),Z6238,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,(R (R Z7139 u46 46) u110 110),Z2577,Z2577⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z982 91),Z5076,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6722,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2855 u120 120),Z7445,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z475,Z4178,Z475,Z475⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5550,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R (R Z6871 u46 46) u110 110),Z2117,Z2117⟩,⟨Z3105,Z7739,Z3105,Z3105⟩⟩,⟨⟨(R Z642 u5 5),Z4436,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1470,Z5990,Z1470,Z1470⟩,⟨Z2389,Z7001,Z2389,Z2389⟩,Z3337⟩,⟨⟨Z781,(R Z4606 u120 120),Z781,Z781⟩,⟨(R u88 Z1634 88),Z6344,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2619 u52 52),(R (R Z7182 u46 46) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3595⟩⟩,⟨⟨⟨Z191,Z4052,Z191,Z191⟩,⟨(R u116 (R u88 Z1028 88) 116),(R Z5123 u120 120),(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u101 Z1932 101),(R (R Z6758 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2932 121),(R (R Z7476 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z511,Z4242,Z511,Z511⟩,⟨Z1355,(R Z5703 u120 120),Z1355,Z1355⟩,⟨(R Z2195 u44 44),Z6903,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3180,(R (R Z7782 u46 46) u110 110),Z3180,Z3180⟩⟩,⟨⟨Z682,Z4476,Z682,Z682⟩,⟨(R u22 Z1511 22),Z6066,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2431,Z7029,Z2431,Z2431⟩,Z3386⟩,⟨⟨(R u72 Z811 72),Z4652,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z6510 u46 46) u110 110),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2693 116),(R (R Z7259 u46 46) u110 110),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z816,Z4666,Z816,Z816⟩,⟨Z1761,Z6534,Z1761,Z1761⟩,⟨(R (R u116 Z2698 116) u120 120),Z7269,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4078,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 (R u88 Z1034 88) 116),Z5132,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u101 Z1941 101),Z6774,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),(R Z7482 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4262,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1365 27),(R Z5734 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2205 108),Z6912,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7794,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z698,(R Z4498 u120 120),Z698,Z698⟩,⟨Z1519,(R (R Z6080 u46 46) u110 110),Z1519,Z1519⟩,⟨Z2443,Z7039,Z2443,Z2443⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z878 u85 85),Z4706,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1819,(R (R Z6605 u46 46) u110 110),Z1819,Z1819⟩,⟨Z2764,(R (R Z7356 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4116,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u22 Z1115 22),Z5171,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1996 101),Z6801,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2955 57),(R (R Z7540 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z582,Z4304,Z582,Z582⟩,⟨(R u91 Z1389 91),Z5778,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),(R (R Z6940 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3265,(R (R (R Z7841 u46 46) u110 110) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z729,Z4530,Z729,Z729⟩,⟨(R Z1551 u86 86),Z6162,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2547,Z7090,Z2547,Z2547⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z934 u86 86),Z5020,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u108 Z1855 108),(R (R Z6668 u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2824,Z7401,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z5309 u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2058 u120 120),(R (R Z6850 u46 46) u110 110),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7699 u46 46) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4408 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z5852,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2296 37),(R (R Z6986 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3281⟩,⟨⟨Z768,Z4566,Z768,Z768⟩,⟨(R u91 Z1592 91),Z6282,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2582 116),(R (R Z7160 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3862,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1010 u24 24),Z5105,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1893 101),(R Z6730 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2867,(R Z7452 u128 128),Z2867,Z2867⟩⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨Z1329,Z5587,Z1329,Z1329⟩,⟨(R u108 Z2145 108),Z6881,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3136 121),(R (R Z7754 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z666,Z4448,Z666,Z666⟩,⟨(R Z1495 u85 85),(R (R Z6007 u46 46) u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2403,(R Z7008 u128 128),Z2403,Z2403⟩,Z3353⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨(R Z1655 u128 128),Z6369,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2630 116),Z7194,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u72 Z820 72),(R Z4678 u120 120),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1773,(R (R Z6548 u46 46) u110 110),Z1773,Z1773⟩,⟨(R u37 Z2708 37),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4086,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u22 (R u21 Z1049 21) 22),Z5137,(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u37 Z1960 37),Z6783,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),Z7512,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4272,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1375 27),Z5742,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2253 108),Z6917,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7805 u46 46) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z705,Z4506,Z705,Z705⟩,⟨Z1530,Z6090,Z1530,Z1530⟩,⟨(R u108 Z2466 108),Z7060,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z890 22),(R Z4714 u120 120),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6618,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2800 u120 120),(R (R Z7364 u46 46) u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4124,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u21 Z1164 21),Z5177,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2000 101),Z6829,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2975 121),(R (R Z7552 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4312,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1395 27),Z5788,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),(R Z6945 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3269,(R Z7848 u128 128),Z3269,Z3269⟩⟩,⟨⟨Z739,(R Z4538 u120 120),Z739,Z739⟩,⟨(R u27 Z1558 27),(R (R Z6209 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2562 u52 52),Z7125,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),Z5059,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1860 116),(R Z6711 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2831,Z7408,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,⟨Z1254,Z5366,Z1254,Z1254⟩,⟨(R u57 Z2074 57),(R Z6855 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3052,(R (R Z7721 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z619,Z4416,Z619,Z619⟩,⟨(R u91 Z1427 91),Z5872,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),Z6992,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3317⟩,⟨⟨Z773,Z4580,Z773,Z773⟩,⟨Z1603,Z6296,Z1603,Z1603⟩,⟨Z2586,Z7165,Z2586,Z2586⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3874,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5110,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1897 101),Z6740,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2917 57),(R Z7460 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z503,Z4212,Z503,Z503⟩,⟨Z1345,Z5637,Z1345,Z1345⟩,⟨(R u108 Z2159 108),Z6892,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),Z7761,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨Z2414,Z7014,Z2414,Z2414⟩,Z3375⟩,⟨⟨(R Z802 u8 8),Z4624,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6379 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2677 116),Z7207,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z826,Z4686,Z826,Z826⟩,⟨Z1791,Z6570,Z1791,Z1791⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7292 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z331 72),Z4095,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5154,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u37 Z1971 37),Z6788,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2946,Z7520,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),Z4280,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5750,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),(R (R Z6926 u46 46) u110 110),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3251,Z7810,Z3251,Z3251⟩⟩,⟨⟨(R Z719 u110 110),Z4514,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1538,(R Z6098 u128 128),Z1538,Z1538⟩,⟨(R (R Z2485 u110 110) u128 128),Z7072,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z901 22),Z4722,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u116 Z1847 116),(R (R Z6654 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2804 u86 86),Z7372,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4136,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1181 88),(R Z5188 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6836,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7558,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4384,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1399 27),(R Z5819 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6951,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3273⟩,⟨⟨Z754,Z4546,Z754,Z754⟩,⟨(R u27 Z1565 27),Z6214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),Z7134,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),Z5071,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z6716,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2852,(R (R Z7438 u46 46) u110 110),Z2852,Z2852⟩⟩,⟨⟨Z466,Z4172,Z466,Z466⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5402,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z6861,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7735 u46 46) u110 110),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z634,Z4430,Z634,Z634⟩,⟨Z1446,Z5962,Z1446,Z1446⟩,⟨Z2383,Z6998,Z2383,Z2383⟩,Z3327⟩,⟨⟨Z777,Z4588,Z777,Z777⟩,⟨Z1625,(R (R Z6325 u46 46) u110 110),Z1625,Z1625⟩,⟨Z2606,Z7177,Z2606,Z2606⟩,Z3589⟩⟩,⟨⟨⟨Z182,Z3881,Z182,Z182⟩,⟨(R u116 (R u88 Z1022 88) 116),Z5115,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1902 101),Z6749,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2929 57),Z7466,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z508,Z4228,Z508,Z508⟩,⟨Z1352,Z5671,Z1352,Z1352⟩,⟨(R Z2191 u44 44),Z6899,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3155,Z7771,Z3155,Z3155⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨Z1506,Z6057,Z1506,Z1506⟩,⟨Z2428,(R (R Z7025 u46 46) u110 110),Z2428,Z2428⟩,Z3382⟩,⟨⟨Z807,Z4644,Z807,Z807⟩,⟨Z1726,Z6391,Z1726,Z1726⟩,⟨(R u116 Z2687 116),(R (R Z7242 u46 46) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4694 u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1814,(R (R Z6579 u46 46) u110 110),Z1814,Z1814⟩,⟨(R u101 Z2738 101),(R (R Z7301 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4106 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5163,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1985 101),Z6796,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2951 57),Z7528,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z570,Z4292,Z570,Z570⟩,⟨(R u91 Z1384 91),(R Z5764 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2261 108),Z6935,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3259 u128 128),(R (R Z7834 u46 46) u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z723 u110 110),Z4522,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1547 u86 86),(R (R Z6145 u46 46) u110 110),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2523 121),(R Z7081 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u86 86),Z4730,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1851,(R (R Z6663 u46 46) u110 110),Z1851,Z1851⟩,⟨Z2811,(R (R Z7386 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨(R u72 Z2046 72),Z6843,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7688,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4396,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1403 27),(R Z5848 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2287 37),Z6957,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3277⟩,⟨⟨Z763,Z4554,Z763,Z763⟩,⟨(R u91 Z1585 91),Z6258,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),Z7140,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z5078,Z985,Z985⟩,⟨(R u101 Z1889 101),Z6723,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2856 u120 120),(R (R Z7447 u46 46) u110 110),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z478,Z4180,Z478,Z478⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5568 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,(R (R Z6872 u46 46) u110 110),Z2137,Z2137⟩,⟨(R u57 Z3106 57),(R Z7740 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,Z4438,Z647,Z647⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨Z2392,(R (R Z7003 u46 46) u110 110),Z2392,Z2392⟩,Z3339⟩,⟨⟨Z783,(R Z4608 u120 120),Z783,Z783⟩,⟨(R u88 Z1640 88),Z6358,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u116 Z2621 116),Z7186,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4058,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1029,Z5127,Z1029,Z1029⟩,⟨(R u101 Z1934 101),Z6759,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2933 121),(R (R Z7477 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1356,Z5710,Z1356,Z1356⟩,⟨(R u108 Z2197 108),Z6907,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3182 u46 46),(R (R Z7784 u46 46) u110 110),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z683,Z4482,Z683,Z683⟩,⟨(R u22 Z1514 22),Z6068,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2432,(R Z7030 u128 128),Z2432,Z2432⟩,Z3388⟩,⟨⟨(R u72 Z812 72),(R Z4658 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6511 u46 46) u110 110),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R (R u116 Z2694 116) u120 120),Z7262,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32009 ok32009)
