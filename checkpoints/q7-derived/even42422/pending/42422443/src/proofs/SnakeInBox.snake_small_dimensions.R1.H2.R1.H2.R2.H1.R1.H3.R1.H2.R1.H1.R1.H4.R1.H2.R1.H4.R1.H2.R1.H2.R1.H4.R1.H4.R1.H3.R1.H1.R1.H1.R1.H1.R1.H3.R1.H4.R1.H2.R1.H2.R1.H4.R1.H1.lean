import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s35645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 1342130966965354530) (lf 864776900026302492) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 9372081032898448162936) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 9445723834631716569100) (lf 2007251) (lf 2007251))) (node (node (lf 3154370567) (lf 711652313336627224) (lf 3154370567) (lf 3154370567)) (node (lf 1515687) (lf 125357748519012) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 120954265763888) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 122052099473456) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 963877533915988008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 9297942725255005323292) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930430971973) (lf 1062970465587003443) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 9445777904215524180028) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15101075601) (lf 1035935129564659776) (lf 15101075601) (lf 15101075601)) (node (lf 1728707) (lf 7084360466799689891884) (lf 1728707) (lf 1728707)) (node (lf 7315742821) (lf 1044909887320621064) (lf 7315742821) (lf 7315742821)) (node (lf 3244331) (lf 1153052355081388112) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1008893187614048286) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 1071955126732570632) (lf 7852499029) (lf 7852499029)) (node (lf 8389566549) (lf 999883785980215322) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957907) (lf 711654512359882780) (lf 12147957907) (lf 12147957907)) (node (lf 8120639541) (lf 1144050654458658936) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 140754065293360) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 130849266335792) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861595) (lf 1026927928967725100) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 1035937875927810076) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118569510) (lf 1153057310265835630) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358772929) (lf 140746078945348) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12148121763) (lf 139651400097918) (lf 12148121763) (lf 12148121763)) (node (lf 8486466157489772093634) (lf 8265105209906579554348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135037413930598604) (lf 8117261023746805940236) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 83572548526104) (lf 13355786375) (lf 13355786375)) (node (lf 3288719401) (lf 837764098355052588) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553853078) (lf 990890333708189708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 1071941381092048922) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 1116978478823964700) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1008916277895102488) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 120958292295748) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 1153052355081388080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080595991) (lf 878307492533633076) (lf 2080595991) (lf 2080595991)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 8121032807) (lf 9445426594857286320136) (lf 8121032807) (lf 8121032807)) (node (lf 3211529) (lf 999907975236288582) (lf 3211529) (lf 3211529))) (node (node (lf 11342766243) (lf 1026943873429831776) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 1135017069340753972) (lf 876635) (lf 876635)) (node (lf 1144045712696787118) (lf 846753700323491852) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342663))) (node (node (node (lf 900812294115631238) (lf 13422952587) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482805) (lf 1135006071808557108) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 98416626106394) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 8707908122574102265882) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893321) (lf 963877533244899358) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 8264898035527627112476) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 1112511167039520838) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 999902477678149692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100797085) (lf 1008913531397734458) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 1026930677478359080) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 8781496930589865377800) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424537) (lf 9445795924111591833670) (lf 3424537) (lf 3424537))) (node (node (lf 11342766217) (lf 1117019164512288870) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226382986) (lf 9372081002112122585152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657936465) (lf 8117459182130410602508) (lf 8657936465) (lf 8657936465)) (lf 3162463)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 7315267629) (lf 1026906486611935260) (lf 7315267629) (lf 7315267629)) (node (lf 184724396580942) (lf 1112473779482869768) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 9445732841830971326476) (lf 2056419) (lf 2056419))) (node (node (lf 148439304617990) (lf 109964250251288) (lf 148439304617990) (lf 148439304617990)) (node (lf 1466535) (lf 139651399680126) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 122053777408048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889361469) (lf 140746078847024) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8043618172539877081226) (lf 1026927928699289640) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714830349899919622172) (lf 8486313007608072929308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604257418583777348) (lf 1062971565098647603) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 8658067553) (lf 108857020432452) (lf 8658067553) (lf 8658067553))) (node (node (lf 1008911880251736208) (lf 1135014321366990912) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1459221259480481796) (lf 7084387488397454164012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389501029) (lf 8707854069482969071624) (lf 8389501029) (lf 8389501029)) (node (lf 3375413) (lf 9445732885811436437596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 873787397950750854) (lf 3441021) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 385063) (lf 774711504548495400) (lf 385063) (lf 385063)) (node (lf 134155184283858) (lf 98415686320140) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852433461) (lf 1153006175592513562) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147990681) (lf 837755301926486044) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 8264843990133075312664) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 103359462211635) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 1062970465587003440) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 1135014320024813612) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777063) (lf 8117197971152999383048) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 1071977664975962180) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15369347241) (lf 1026937276360065108) (lf 15369347241) (lf 15369347241)) (node (lf 8486466157489704943750) (lf 6862999539014284247086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298226494919463764140) (lf 8781343810401557757964) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522881))) (node (node (node (lf 1122313) (lf 92368641548328) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 1008900884195442732) (lf 4362477613) (lf 4362477613)) (node (lf 5839167513) (lf 1112516660705427468) (lf 5839167513) (lf 5839167513)) (node (lf 2089207) (lf 8707755000186771390490) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 1144000076588236828) (lf 10671546515) (lf 10671546515)) (node (lf 4228341787) (lf 9150539907251877609496) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161129118) (lf 135805256138820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747998) (lf 999902477678051388) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52231030431771) (lf 1035935128759353396) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 9150539910550412492830) (lf 8523341871) (lf 8523341871)) (node (lf 7047258153) (lf 74772159791112) (lf 7047258153) (lf 7047258153)) (node (lf 3178765) (lf 1153030364848586822) (lf 3178765) (lf 3178765))) (node (node (lf 11745419427) (lf 1117015865977405536) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 9298023806540972556346) (lf 1794253) (lf 1794253)) (node (lf 8657952877) (lf 8191201122429109239820) (lf 8657952877) (lf 8657952877)) (lf 3293515))) (node (node (node (lf 1269899) (lf 117660831580246) (lf 1269899) (lf 1269899)) (node (lf 12685090997) (lf 1008908580776837178) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 103366105989168) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 103358656905264) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 1116979578335592478) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 6641602571436743295004) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821471) (lf 1153057307581481030) (lf 17248821471) (lf 17248821471)) (node (lf 9445881518900173848766) (lf 1153024867290447932) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12953313425) (lf 1116994971498381370) (lf 12953313425) (lf 12953313425)) (node (lf 11806492703664705601584) (lf 8265096200508301541416) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1117020816129196200) (lf 990866690986770440) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293467) (lf 1062970465587003472) (lf 3293467) (lf 3293467))) (node (node (lf 15637881001) (lf 1135043458626453624) (lf 15637881001) (lf 15637881001)) (node (lf 129757137707148) (lf 1135030264822464608) (lf 129757137707148) (lf 129757137707148)) (node (lf 8657903665) (lf 8781541968785162420236) (lf 8657903665) (lf 8657903665)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 33538393350157) (lf 1144000076923781148) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 98415418048520) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781713105571002810380) (lf 1728691) (lf 1728691))) (node (node (lf 9731932296) (lf 1008913529116033048) (lf 9731932296) (lf 9731932296)) (node (lf 2023615) (lf 1008923973939626070) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 129754385449008) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 1044943972181000240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569883) (lf 1144021519011135528) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472891) (lf 900822190524940316) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081112293) (lf 1071984262045827123) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658034753) (lf 1062958370958917700) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 117661167542358) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 9297996777246626889772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 8707908112678497615880) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359031) (lf 8781713149551467921500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 109962438246440) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839052823) (lf 98415686483980) (lf 5839052823) (lf 5839052823)) (node (lf 16712114357) (lf 8560136011600552755226) (lf 16712114357) (lf 16712114357))) (node (node (lf 98966516727954) (lf 109964250284060) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622761) (lf 7822194189957278826520) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 1112510066856788028) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 1062971565098647600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12684861581) (lf 109964250431534) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697964) (lf 9371954881531346681884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394310) (lf 693629112627183624) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564758855778496) (lf 1071978764487606340) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125355869667490) (lf 1144030866671910996) (lf 125355869667490) (lf 125355869667490)) (node (lf 127556839325832) (lf 9298023799943902789678) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 891789696731316236) (lf 7449927727) (lf 7449927727)) (lf 3227973))) (node (node (node (lf 1188972293469052932) (lf 95667176431662) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 434227) (lf 864786795630952494) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 1071955127001006092) (lf 8120967253) (lf 8120967253)) (node (lf 8658034793) (lf 1062934181703188506) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642887) (lf 774706006654812190) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 9298167903037351002136) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 130849266237491) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 1153024867290349628) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14966579355) (lf 864793392365174842) (lf 14966579355) (lf 14966579355)) (node (lf 12953575583) (lf 7084360464600666636328) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659657) (lf 1062924286098276360) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293453) (lf 8781641079862801956934) (lf 3293453) (lf 3293453))) (node (node (lf 15503515783) (lf 1144037463741677664) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9150539925943575281722) (lf 1794255) (lf 1794255)) (node (lf 7449944145) (lf 891789696731480076) (lf 7449944145) (lf 7449944145)) (lf 3244369))) (node (node (node (lf 147337511018500) (lf 136349106659448) (lf 147337511018500) (lf 147337511018500)) (node (lf 16443220149) (lf 109964048859200) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 7986511920) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 999902477677985840) (lf 16980599019) (lf 16980599019))) (node (node (lf 50031738724379) (lf 1144021518340046878) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 8264916049926136627228) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181475939) (lf 129750358917200) (lf 7181475939) (lf 7181475939)) (node (lf 8658083965) (lf 8781641074365243818044) (lf 8658083965) (lf 8658083965))) (node (node (lf 12953297049) (lf 1144021520219095098) (lf 12953297049) (lf 12953297049)) (node (lf 17248559295) (lf 9150593959243499175976) (lf 17248559295) (lf 17248559295)) (node (lf 893035) (lf 1071931485487398920) (lf 893035) (lf 893035)) (node (lf 3490079) (lf 1062971565098647632) (lf 3490079) (lf 3490079))) (node (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 13577380159482652917808) (lf 1044912086343876620) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 837756401773658142) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 1112510063367127048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 84666959134746) (lf 8121131109) (lf 8121131109))) (node (node (lf 1728659) (lf 1035935126880305176) (lf 1728659) (lf 1728659)) (node (lf 9076653869361316282518) (lf 1144037460319125600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 130853897093168) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 120952453726256) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10537361549) (lf 878307491996762156) (lf 10537361549) (lf 10537361549)) (node (lf 103916399599773) (lf 9297996768450533867548) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611234) (lf 1153057309863182440) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002337) (lf 122052099571780) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15235080355) (lf 126457260564582) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 1026930677746794540) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 9445804897225986129928) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359035) (lf 9445777922907221852254) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 9664815171) (lf 319495) (lf 319495)) (node (lf 26941189365801) (lf 1134999474738790440) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 76971183071244) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 84667764604954) (lf 16443547861) (lf 16443547861))) (node (node (lf 116560313417880) (lf 963877533110681628) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953526425) (lf 8264952076524132401176) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 5369266227) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 1071984262045827120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 9372062967922403770396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 8117261021547782684680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 1071986461069115460) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 9297996781644673400884) (lf 745551) (lf 745551)) (node (lf 140203773452463) (lf 1044912086343614476) (lf 140203773452463) (lf 140203773452463)) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 102264246198330) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482931) (lf 837768496401563700) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 98416625844250) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 8560280126788628873242) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410057) (lf 109961767116830) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029082) (lf 9371657643955939688476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 140754065293380) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 8560181066288524214332) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459926) (lf 954865384912748602) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 8264979106917989695528) (lf 17114325179) (lf 17114325179)) (node (lf 128108608430249) (lf 846751502105542664) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244303) (lf 8781650087062056714310) (lf 3244303) (lf 3244303))) (node (node (lf 57727649128457) (lf 1135032459752079460) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 7449747505) (lf 1062926485121695756) (lf 7449747505) (lf 7449747505)) (lf 3195229))) (node (node (node (lf 774704907479523466) (lf 139647641542782) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 516135) (lf 1144019868133081152) (lf 516135) (lf 516135)) (node (lf 53332555816989) (lf 12013142064) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816731) (lf 1153024867290284080) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426501156891) (lf 878304193193394216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311925) (lf 7084333436405832597532) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 135805658841168) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 8781650081564498575420) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15101075613) (lf 1008911878976176192) (lf 15101075613) (lf 15101075613)) (node (lf 1153027620231151800) (lf 9150611973642008690728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 8707754990291166740488) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 1071984262045827152) (lf 3457321) (lf 3457321))) (node (node (lf 7181131823) (lf 774704907478728732) (lf 7181131823) (lf 7181131823)) (node (lf 647239) (lf 9298276029010826690656) (lf 647239) (lf 647239)) (node (lf 111830139851395718072385586) (lf 8191345237617185357836) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 109961632940060) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 12013461552) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8560289126291302236172) (lf 2007219) (lf 2007219))) (node (node (lf 5301985311) (lf 878294296514854936) (lf 5301985311) (lf 5301985311)) (node (lf 1515671) (lf 126457260146790) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 135804450734128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 127550328700976) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 1008898684836642856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 6862999529118679597084) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 1062970470351863900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8658067577) (lf 8781713131959281877052) (lf 8658067577) (lf 8658067577))) (node (node (lf 864778000343957648) (lf 1116998270033264704) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1859779) (lf 900818893063749676) (lf 1859779) (lf 1859779)) (node (lf 8389501035) (lf 1062924286098538504) (lf 8389501035) (lf 8389501035)) (node (lf 3309867) (lf 8560289170271767347292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 401455) (lf 1116979578671136798) (lf 401455) (lf 401455)) (node (lf 7852433477) (lf 1153019920025387016) (lf 7852433477) (lf 7852433477)) (node (lf 8389566517) (lf 1044919782925008922) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147990675) (lf 878294296783290396) (lf 12147990675) (lf 12147990675)) (node (lf 4362543145) (lf 1144052853481914492) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 103366106054716) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 140746078945328) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345243) (lf 1035935128222482476) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 1117002669220626460) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777123) (lf 630578717843881992) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 999920069864292420) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15369347235) (lf 963886881576763476) (lf 15369347235) (lf 15369347235)) (node (lf 7896134315035445444742) (lf 9371909854331165917228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598572) (lf 8191048000041778364428) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375425) (lf 9445795942803289505896) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 85771571781660) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 864785696119324716) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 1112510063635562508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 891797393983979546) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 1117002668952191000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194702) (lf 122057803939908) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 891816085010546748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915351) (lf 109964250480692) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 8264916051025648255006) (lf 4228341807) (lf 4228341807)) (node (lf 7047274537) (lf 846751500763267080) (lf 7047274537) (lf 7047274537)) (node (lf 3227913) (lf 1044943972181082182) (lf 3227913) (lf 3227913))) (node (node (lf 11745435815) (lf 1035951068926492768) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 9298167918430513791028) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144045712428351662) (lf 7305757406889440149516) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3162443))) (node (node (node (lf 900812294652502150) (lf 13423370384) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1387141674337476658) (lf 864793392700719162) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14832853203) (lf 1112510064575086618) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 9445777885523826507802) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253513) (lf 1008893187278503966) (lf 1253513) (lf 1253513)) (node (lf 35738222026797) (lf 8412471988117571960860) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838161) (lf 1112516664597741638) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 1044938474622943292) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671562897) (lf 1026922978950807610) (lf 10671562897) (lf 10671562897)) (node (lf 70922862567473) (lf 1035937876733116456) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117020816129425608) (lf 9445579717244617195528) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162395) (lf 9445804931310846591046) (lf 3162395) (lf 3162395))) (node (node (lf 15637749927) (lf 1135033563021803622) (lf 15637749927) (lf 15637749927)) (node (lf 15906611405) (lf 1008923977697722454) (lf 15906611405) (lf 15906611405)) (node (lf 8657936433) (lf 8191246158425383026700) (lf 8657936433) (lf 8657936433)) (lf 3277151)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 4094009357) (lf 1035913685866692636) (lf 4094009357) (lf 4094009357)) (node (lf 5839167571) (lf 98415417884680) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8707908114877520871436) (lf 2056403) (lf 2056403))) (node (node (lf 148439304618014) (lf 954870333587488792) (lf 148439304618014) (lf 148439304618014)) (node (lf 1466519) (lf 1008922874427998292) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 135804584968240) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 108857020432432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 1035935127954047016) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 9150395794262824747036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307766132963) (lf 1062971569863491678) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658067521) (lf 990900775847247940) (lf 8658067521) (lf 8658067521))) (node (node (lf 1008911880251703440) (lf 1144019867797536832) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 11953940565910645915652) (lf 900822191598682156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693613) (lf 8781641045777941495816) (lf 7315693613) (lf 7315693613)) (node (lf 3391797) (lf 8707908158857985982556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 909359) (lf 783718703803252776) (lf 909359) (lf 909359)) (node (lf 1761367) (lf 135799081664524) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 846761396904886298) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474329) (lf 864776899690758172) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 9150287705672744402968) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701903) (lf 103366106153020) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224653533) (lf 1071977664975962160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286285) (lf 1144021519279570988) (lf 1286285) (lf 1286285)) (node (lf 139100905971869) (lf 8412724189696705167388) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608413863) (lf 8559919828922833928200) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124410592) (lf 1153042459476590660) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 15369412777) (lf 1035944475614822484) (lf 15369412777) (lf 15369412777)) (node (lf 128106595147913) (lf 9297969756748374245422) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 9445426597056309575692) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3547567))) (node (node (node (lf 1188963496369373188) (lf 107213659177000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477609) (lf 1116987275252531244) (lf 4362477609) (lf 4362477609)) (node (lf 8120967255) (lf 1062947927746248716) (lf 8120967255) (lf 8120967255)) (node (lf 2023655) (lf 990876586591518746) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 1144021518205829148) (lf 14429642899) (lf 14429642899)) (node (lf 8254873627) (lf 8265105198911463276568) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918370892693662) (lf 129749620391987) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 1044938474622844988) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551960982613777399830) (lf 1116999922052169780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 900814494748737576) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738601) (lf 990866690986606600) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195149) (lf 8191345269503022563398) (lf 3195149) (lf 3195149))) (node (node (lf 15503515811) (lf 1135030260728823904) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 1008916280176803898) (lf 1925325) (lf 1925325)) (node (lf 7449976913) (lf 8560136003903971360780) (lf 7449976913) (lf 7449976913)) (lf 3342667))) (node (node (node (lf 1155085) (lf 123154967126112) (lf 1155085) (lf 1155085)) (node (lf 12685090997) (lf 1116994971833925690) (lf 12685090997) (lf 12685090997)) (node (lf 16846151899) (lf 135802302988336) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 891816085010481200) (lf 8389615675) (lf 8389615675))) (node (node (lf 17044376608787) (lf 1116999920575774750) (lf 17044376608787) (lf 17044376608787)) (node (lf 33539064504349) (lf 6862963500321660567580) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 120958292295760) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 8191345264005464424508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100797073) (lf 1116999922454822970) (lf 15100797073) (lf 15100797073)) (node (lf 11806492703664705568816) (lf 9150539916047970631720) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1117020815994978472) (lf 999873890375729160) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326235) (lf 1071977664975962192) (lf 3326235) (lf 3326235))) (node (node (lf 15637749897) (lf 1144050654123114616) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 1035953272043389028) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 9445624755439914237964) (lf 7047094321) (lf 7047094321)) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477755949) (lf 756691608480841758) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 135798813392904) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 9445795892225754628108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1026904287253135384) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 1144031962760986710) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 129750358917168) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 1062958370958917680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 878297596391964716) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665325) (lf 7822257242551085383708) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906709733) (lf 1112519965414375528) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 1071965570347876420) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 811043) (lf 123158725681248) (lf 811043) (lf 811043)) (node (lf 12027736546106338197510) (lf 900825490133614636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639781) (lf 9445777875628221857800) (lf 139104127639781) (lf 139104127639781)) (node (lf 3408183) (lf 9445795936206219739228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 15973343398) (lf 1008898685172187176) (lf 15973343398) (lf 15973343398)) (node (lf 122609976631495) (lf 135799081828364) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8781496940485470027802) (lf 16980549861) (lf 16980549861))) (node (node (lf 116558702772370) (lf 954848892238331932) (lf 116558702772370) (lf 116558702772370)) (node (lf 12416622745) (lf 8264916047727113371672) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 1153024870713393212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 1071978764487606320) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14832345229) (lf 1008901983371526190) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401697948) (lf 9150611967044938924060) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394278) (lf 6936669400828223897608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157563659344150720) (lf 1062977062656868420) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125356406538402) (lf 1008923977362178134) (lf 125356406538402) (lf 125356406538402)) (node (lf 127556839325832) (lf 7084387492795500675124) (lf 127556839325832) (lf 127556839325832)) (node (lf 8523735087) (lf 76971183046668) (lf 8523735087) (lf 8523735087)) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 107214061830190) (lf 110510650499207) (lf 110510650499207)) (node (lf 483379) (lf 109962840899630) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 1112519959240359948) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 1071941381092147226) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7895918115861830975622) (lf 783713205909569566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528610971) (lf 9371954879332323426328) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690051153) (lf 130853897093188) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 891816085681651772) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966579351) (lf 878307492936286266) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 9297969753449839362088) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659625) (lf 1071931485487235080) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326221) (lf 9445723866517553774662) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 1035953271707844708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 8265105217603160948794) (lf 1925327) (lf 1925327)) (node (lf 7449944113) (lf 76971183210508) (lf 7449944113) (lf 7449944113)) (lf 3260753))) (node (node (node (lf 147337511141389) (lf 136352529252472) (lf 147337511141389) (lf 147337511141389)) (node (lf 2007221) (lf 1008911879311720512) (lf 2007221) (lf 2007221)) (node (lf 9224371956933029675162) (lf 16576446512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1044938474622779440) (lf 16980599003) (lf 16980599003))) (node (node (lf 50031738740763) (lf 878296496611885096) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860061) (lf 9150359765465805717532) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 135805524607056) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 9445723861019995635772) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15100780697) (lf 109964250579008) (lf 15100780697) (lf 15100780697)) (node (lf 12953559225) (lf 9298167911833444024360) (lf 12953559225) (lf 12953559225)) (node (lf 909419) (lf 1152996279988027400) (lf 909419) (lf 909419)) (node (lf 3375401) (lf 1071978764487606352) (lf 3375401) (lf 3375401))) (node (node (lf 7181033517) (lf 109961364504600) (lf 7181033517) (lf 7181033517)) (node (lf 663631) (lf 9150548947436481200212) (lf 663631) (lf 663631)) (node (lf 1007733) (lf 1062926485121794060) (lf 1007733) (lf 1007733)) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 109961767157790) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 1044933528968298504) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 891797393312710682) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 1116999920173121560) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1117018061578109028) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 140746078707760) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 122052099571760) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12684861595) (lf 109964250415148) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 8265006121918684200988) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 1071986461069115443) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 127550328799300) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11611218083) (lf 136352864755832) (lf 11611218083) (lf 11611218083)) (node (lf 118210990497927) (lf 1035937877001551916) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 693631311650439180) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391803) (lf 8781713150650979549278) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 85771235647516) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 1144006673993547816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 98415686582284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547829) (lf 990876586591420442) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579607) (lf 1008892087766876188) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 8264979098121896673304) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 12013142084) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131196) (lf 1153049056546455600) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607389) (lf 1144021519413788718) (lf 14832607389) (lf 14832607389)) (node (lf 4362592315) (lf 6420223629252828135454) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 8559982879317617229832) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1153051255569743940) (lf 3547567) (lf 3547567))) (node (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 8265006135112823734324) (lf 876623) (lf 876623)) (node (lf 1144045712696983758) (lf 1062926485121531916) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 107214867136570) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 864790094165835828) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 135800021188634) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284712) (lf 8707854079378573721626) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1261038683667218440) (lf 109964250300446) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 6420223628153316507676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 108863664291910) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 8707755018878469062716) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671595673) (lf 954870335869190202) (lf 10671595673) (lf 10671595673)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899593) (lf 8117414143935113560072) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260687) (lf 9445732873716808532038) (lf 3260687) (lf 3260687))) (node (node (lf 10920940896786848227366) (lf 1135032463510175844) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 8657936489) (lf 1071933684510654476) (lf 8657936489) (lf 8657936489)) (lf 3244381))) (node (node (node (lf 918820095555379338) (lf 139651064135806) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123072213014) (lf 116561655496788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 16576544816) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 108856349327408) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426366930962) (lf 878307491728326696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221912093) (lf 900815593455075356) (lf 35738221912093) (lf 35738221912093)) (node (lf 8634112179769926238370) (lf 140749501890640) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808577) (lf 9445732868219250393148) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12953264273) (lf 1008913531800387648) (lf 12953264273) (lf 12953264273)) (node (lf 565315) (lf 9150620980841263448104) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 9445624753240890982408) (lf 16040943843) (lf 16040943843)) (node (lf 3522857) (lf 1153049056546455632) (lf 3522857) (lf 3522857))) (node (node (lf 1342104577880981538) (lf 783712106733486108) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8560280119092047478796) (lf 2023669) (lf 2023669)) (lf 3506535))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 954848892573876252) (lf 4094042157) (lf 4094042157)) (node (lf 16040845519) (lf 806221308240166920) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8707863078881247084556) (lf 2056439) (lf 2056439))) (node (node (lf 148437157003270) (lf 774702708119928856) (lf 148437157003270) (lf 148437157003270)) (node (lf 2023609) (lf 136352864796792) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 122052099334192) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 129749620391984) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618172539944263818) (lf 1008913530189774888) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 7084360458003596869660) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604257418583777378) (lf 1112518865097424988) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590881) (lf 9445795918614033694780) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008893188419813520) (lf 1116999922857476160) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1459221260487139394) (lf 8264952087519248678956) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742765) (lf 1071931485487497224) (lf 7315742765) (lf 7315742765)) (node (lf 3326251) (lf 8707863122861712195676) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1134993977180651550) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 806229005090111500) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 1062934181702926362) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295474323) (lf 783712106397941788) (lf 14295474323) (lf 14295474323)) (node (lf 4362543129) (lf 6346382606463792283672) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034775) (lf 135802303053884) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719085) (lf 999920069864292400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 1116987274916986924) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 1135017067730141212) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608643271) (lf 7305541231908302716936) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 1044956066809086020) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15369412771) (lf 1008922874092453972) (lf 15369412771) (lf 15369412771)) (node (lf 8486430125394151096454) (lf 9298167914032467279916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1067481769849749676) (lf 8559982881516640485388) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3408193) (lf 9445804950002544263272) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 107212853870620) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 109962706681900) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 1112511163147206668) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 8117459189826991996954) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1134992877333479452) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 7896161310237346398232) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 135804584968260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 103359462277180) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 1026919680415924276) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 74771354484744) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293449) (lf 1062958370958999622) (lf 3293449) (lf 3293449))) (node (node (lf 11342766215) (lf 1035951072684589152) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 8265006138411358617658) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 846753701128798220) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3195211))) (node (node (node (lf 900812294652559497) (lf 116557897359444) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136882) (lf 109963646206010) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 1112511164086730778) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 8781713113267584204826) (lf 2056315) (lf 2056315))) (node (node (lf 1515673) (lf 1008913529518686238) (lf 1515673) (lf 1515673)) (node (lf 35738222026781) (lf 8486258964412544385052) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490653) (lf 1062958375723958342) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 1062952873400860732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12953313433) (lf 1026927929907249210) (lf 12953313433) (lf 12953313433)) (node (lf 96718788228421268288241712) (lf 1117002670025932840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129425576) (lf 891787497708224520) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195163) (lf 999920069864292432) (lf 3195163) (lf 3195163))) (node (node (lf 128104447402121) (lf 1144040762276560998) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738445) (lf 1117010368754810966) (lf 14832738445) (lf 14832738445)) (node (lf 7315529777) (lf 8560181039900245147660) (lf 7315529777) (lf 7315529777)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 1116978479159509020) (lf 7315365933) (lf 7315365933)) (node (lf 14430150867) (lf 135798813229064) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8781695091172493295628) (lf 2056371) (lf 2056371))) (node (node (lf 1216014783430770694) (lf 963877532842246168) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1564839) (lf 1135023663994601556) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 127555362160688) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 990900775847247920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 9297969746852769595420) (lf 106115557187765) (lf 106115557187765)) (node (lf 15638241507) (lf 1112518865231642718) (lf 15638241507) (lf 15638241507)) (node (lf 70926889394241) (lf 999907975236206660) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008911880117485712) (lf 1144021520621748288) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 8707863076682223829000) (lf 8389500973) (lf 8389500973)) (node (lf 3424565) (lf 8781695135152958406748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 837761899331797032) (lf 7449468967) (lf 7449468967)) (node (lf 5839151175) (lf 846775145632071692) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 846761397710192666) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670937) (lf 878307490923020316) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 8264898033328603856920) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 103362079621180) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 1153042459476590640) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1548445) (lf 878304193596047406) (lf 1548445) (lf 1548445)) (node (lf 139100905906333) (lf 9150593952646429409308) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526599) (lf 8707493781512778776584) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410560) (lf 1044957166320730180) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15369412781) (lf 1117009268907638868) (lf 15369412781) (lf 15369412781)) (node (lf 15570903238) (lf 9297996778346138517550) (lf 15570903238) (lf 15570903238)) (node (lf 1957999) (lf 846753699786522636) (lf 1957999) (lf 1957999)) (lf 3178821))) (node (node (node (lf 1188972292462395396) (lf 94567664803884) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11215908654132681343016) (lf 1135001673762045996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 1112518859728715788) (lf 6510272537) (lf 6510272537)) (node (lf 2023639) (lf 999883785980477466) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 756691608145297438) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 9150548914451132366872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 129754385449028) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 1062952873400762428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579287) (lf 1135014320561684532) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 8264925063722461151272) (lf 12953575611) (lf 12953575611)) (node (lf 8121032745) (lf 999873890375565320) (lf 8121032745) (lf 8121032745)) (node (lf 3244301) (lf 8560280150977884684358) (lf 3244301) (lf 3244301))) (node (node (lf 11745419399) (lf 1135030264486920288) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 1135017069743407162) (lf 1679499) (lf 1679499)) (node (lf 7449976881) (lf 8707709956493916209164) (lf 7449976881) (lf 7449976881)) (lf 3178833))) (node (node (node (lf 1206988891270258692) (lf 123158389719136) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515701) (lf 1135009370343440442) (lf 1515701) (lf 1515701)) (node (lf 14967070875) (lf 4563820592) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 103359462211632) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 1134993976845107230) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860085) (lf 7084324429206577840156) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668572) (lf 135804584968272) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 8560280145480326545468) (lf 2105473) (lf 2105473))) (node (node (lf 15101075615) (lf 1135009370007896122) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664571351088) (lf 8265105207707556298792) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925227) (lf 1044909887320522760) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1153042459476590672) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160329) (lf 1144050657881211000) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465223) (lf 1117018065336205412) (lf 5436465223) (lf 5436465223)) (node (lf 8657707057) (lf 990868890010124300) (lf 8657707057) (lf 8657707057)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 774706006990356510) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 98415418146824) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 9445804899425009385484) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 1026927927625547800) (lf 1237139) (lf 1237139)) (node (lf 2023591) (lf 1117015862554853472) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 135805524607024) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 1071965570347876400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1279072875734867994) (lf 878300894926897196) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399665309) (lf 8264979100320919928860) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 1153049056546455603) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 1153030364848504900) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368227) (lf 125357748478052) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900350637) (lf 8781713103371979554824) (lf 130307900350637) (lf 130307900350637)) (node (lf 3424567) (lf 9445804943405474496604) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 15973466287) (lf 1026913083681701928) (lf 15973466287) (lf 15973466287)) (node (lf 122609976631447) (lf 891811141905858572) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549845) (lf 9445579727140221845530) (lf 16980549845) (lf 16980549845))) (node (node (lf 116560313385106) (lf 954870333855924252) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622837) (lf 9150359763266782461976) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 1153057306910392380) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664395965) (lf 1153043558988234800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832607389) (lf 1026916381881040942) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401632412) (lf 9150620974244193681436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076843046387410583718) (lf 693629113969360904) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162371) (lf 1071984262045827140) (lf 3162371) (lf 3162371))) (node (node (lf 125356406571170) (lf 1026938375871692886) (lf 125356406571170) (lf 125356406571170)) (node (lf 127556839325832) (lf 900822192135553076) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826438291503) (lf 990868890009862156) (lf 69826438291503) (lf 69826438291503)) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 98965711314996) (lf 92919001391241) (lf 92919001391241)) (node (lf 417827) (lf 1008901983707070510) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 1153019920293822476) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 1153006175592775706) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1253401) (lf 837756401438113822) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 7895918118056491204636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 135805658841156) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985919) (lf 8117459208518689669180) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14966841503) (lf 109963646165050) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 7084387486198430908456) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 1152996279987863560) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162383) (lf 8560289158177139441734) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 1117018061242564708) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 9298167921729048674362) (lf 1695883) (lf 1695883)) (node (lf 8657952849) (lf 999876089398984716) (lf 8657952849) (lf 8657952849)) (lf 3342673))) (node (node (node (lf 1206988891270258692) (lf 138548129915004) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 516153) (lf 1116998270368809024) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 108863664209968) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1062952873400696880) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404224882845128286226) (lf 878297596123529256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 9297933718055750565916) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 130849266335795) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 8560289152679581302844) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12953297041) (lf 954870336271843392) (lf 12953297041) (lf 12953297041)) (node (lf 17248559293) (lf 9371954888128416448552) (lf 17248559293) (lf 17248559293)) (node (lf 16040960235) (lf 891787498379329544) (lf 16040960235) (lf 16040960235)) (node (lf 3408169) (lf 1153043558988234832) (lf 3408169) (lf 3408169))) (node (node (lf 7181131821) (lf 1008889889079164952) (lf 7181131821) (lf 7181131821)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 1071933684510752780) (lf 958563) (lf 958563)) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 954849992085504030) (lf 15906218125) (lf 15906218125)) (node (lf 5704933445) (lf 1112516660436992008) (lf 5704933445) (lf 5704933445)) (node (lf 8121131061) (lf 84667764441114) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1117019161089736806) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 140749501890608) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 127550328799280) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14832345243) (lf 1008900883859898412) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 9298023790048298139676) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616135) (lf 1071986465699643500) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969569) (lf 129749620490308) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12148088995) (lf 136352865214584) (lf 12148088995) (lf 12148088995)) (node (lf 127007083520135) (lf 1117002670294368300) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307497500845) (lf 7305604284502109274124) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178813) (lf 9445795937305731367006) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10134560903) (lf 86870747275294) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 783720902826508332) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951382) (lf 76973800554508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 1044919782925172762) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 8265006119719660945432) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 7986610244) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 1071986461069115440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 837768496066019380) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 7084306415907579953182) (lf 4362592303) (lf 4362592303)) (node (lf 7047274597) (lf 8707556831907562078216) (lf 7047274597) (lf 7047274597)) (node (lf 3383707) (lf 1153052355081388100) (lf 3383707) (lf 3383707))) (node (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 8412580087702768582708) (lf 745539) (lf 745539)) (node (lf 1144045712696983726) (lf 1071933684510490636) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3227975))) (node (node (node (lf 756688309946753158) (lf 105562781081664) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466531) (lf 109963243552820) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 1112492472388780058) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 8781641055673546145818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253527) (lf 954849991749959710) (lf 1253527) (lf 1253527)) (node (lf 1126004372998078618) (lf 7084306414808068325404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 135802974240838) (lf 6510321745) (lf 6510321745)) (node (lf 140204578824415) (lf 9445624781828193304636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671595665) (lf 963877535123947578) (lf 10671595665) (lf 10671595665)) (node (lf 17114325167) (lf 8265006128515753967656) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 8191201120230085984264) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293455) (lf 9445777909713082318918) (lf 3293455) (lf 3293455))) (node (node (lf 10920940896786378440712) (lf 1144039659006836836) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794187) (lf 9298276011418640646208) (lf 1794187) (lf 1794187)) (node (lf 7315726417) (lf 1152998479011282956) (lf 7315726417) (lf 7315726417)) (lf 3277149))) (node (node (node (lf 918828891648401546) (lf 702645114081869848) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515699) (lf 117661167124566) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 120952453488688) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 5369266224) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404369013426501148690) (lf 109964250382376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 8264925057125391384604) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 140754065293392) (lf 1876069) (lf 1876069)) (node (lf 8658083937) (lf 8707908141265799938108) (lf 8658083937) (lf 8658083937))) (node (node (lf 15100747921) (lf 1026926277485690944) (lf 15100747921) (lf 15100747921)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 990866690986868744) (lf 16846282987) (lf 16846282987)) (node (lf 3162411) (lf 1071986461069115472) (lf 3162411) (lf 3162411))) (node (node (lf 1342130966160048162) (lf 810733704497758236) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 778319) (lf 9372081019704308629600) (lf 778319) (lf 778319)) (node (lf 2056437) (lf 8707854071681992327180) (lf 2056437) (lf 2056437)) (lf 3539303))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 3288702989) (lf 1008892088102420508) (lf 3288702989) (lf 3288702989)) (node (lf 130856783569094) (lf 806229004821676040) (lf 130856783569094) (lf 130856783569094)) (node (lf 2023635) (lf 8781650055176219508748) (lf 2023635) (lf 2023635))) (node (node (lf 148439304486918) (lf 878307490654584856) (lf 148439304486918) (lf 148439304486918)) (node (lf 1564851) (lf 138551888052348) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 122057803939888) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492541) (lf 130849266237488) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618171440365453450) (lf 1026913083346157608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 900818891990007836) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134568226422340206660) (lf 1071977664975962163) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70926889590849) (lf 9445804925813288452156) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880251736216) (lf 1135012668542779456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1459212463387459588) (lf 9297969755648862617644) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68726792478821) (lf 1152996279988125704) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309873) (lf 8781650099156684619868) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1144001176435408926) (lf 7449485359) (lf 7449485359)) (node (lf 16443482325) (lf 1112473779751305228) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 1071941381091885082) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670931) (lf 878300893853155356) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 900805697581842456) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 1112497972228702268) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 1044956066809086000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 1116999921515298860) (lf 121506572230797) (lf 121506572230797)) (node (lf 103915996946589) (lf 8265105201110486532124) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777095) (lf 630578719991365640) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 1062970465587003460) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12148121769) (lf 1008922877850550356) (lf 12148121769) (lf 12148121769)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930401964) (lf 8707556834106585333772) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3440961) (lf 9445804952201567518828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 891803995751907463) (lf 86871083409438) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3288703017) (lf 963864887921655852) (lf 3288703017) (lf 3288703017)) (node (lf 8120885333) (lf 1044933529236733964) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 8560181047596826542106) (lf 2040055) (lf 2040055))) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 8265096191712208519192) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194654) (lf 127555362160708) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 990895278289092668) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6375596059) (lf 1026927929504596020) (lf 6375596059) (lf 6375596059)) (node (lf 4228243487) (lf 7084333437505344225310) (lf 4228243487) (lf 4228243487)) (node (lf 8121032805) (lf 891787497708060680) (lf 8121032805) (lf 8121032805)) (node (lf 3326217) (lf 1071965570347958342) (lf 3326217) (lf 3326217))) (node (node (lf 15503532199) (lf 1117015862219309152) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 8412580091001303466042) (lf 1679555) (lf 1679555)) (node (lf 7449976937) (lf 8117414146134136815628) (lf 7449976937) (lf 7449976937)) (lf 3260747))) (node (node (node (lf 1155211) (lf 116561319952468) (lf 1155211) (lf 1155211)) (node (lf 1387172460663054386) (lf 954865385248292922) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832853147) (lf 1112516661644951578) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 9445795899922336022554) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393353) (lf 1026907585788018718) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 9150341751067296202780) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 1153030368271532102) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099733975230) (lf 1071960072789819452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100797081) (lf 1035935129162006586) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705601592) (lf 7896161319033439420456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1049465172316979368) (lf 74772159954952) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277083) (lf 1044956066809086032) (lf 3277083) (lf 3277083))) (node (node (lf 12416524425) (lf 1135043454868357240) (lf 12416524425) (lf 12416524425)) (node (lf 15906480269) (lf 1117015866312949856) (lf 15906480269) (lf 15906480269)) (node (lf 8657903697) (lf 8707754992490189996044) (lf 8657903697) (lf 8657903697)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (node (lf 7315234829) (lf 1134992877669023772) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 1112492471180820488) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 9445777877827245113356) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1008889888743620632) (lf 9731940489) (lf 9731940489)) (node (lf 1564823) (lf 1144030863249358932) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 129749620252720) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 999907975236206640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 7084387479601361141788) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676963) (lf 1062977067421630568) (lf 15906676963) (lf 15906676963)) (node (lf 8658034785) (lf 1044943972181000260) (lf 8658034785) (lf 8658034785))) (node (node (lf 1335331) (lf 116561655914580) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 9150422824656682041388) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792429613) (lf 8781650052977196253192) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 9445777921807710224476) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 12752117926) (lf 864783497096069160) (lf 12752117926) (lf 12752117926)) (node (lf 6376054855) (lf 1112492471449255948) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 8117414153830718210074) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295670941) (lf 109961632899100) (lf 14295670941) (lf 14295670941)) (node (lf 12953526453) (lf 6862963498122637312024) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 135802303152188) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 1044957166320730160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1810589) (lf 878307492130979886) (lf 1810589) (lf 1810589)) (node (lf 7084401006900703232156) (lf 9298167905236374257692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 8781280757807751200776) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124213952) (lf 1062971565098647620) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 98967590600866) (lf 1135023667417153620) (lf 98967590600866) (lf 98967590600866)) (node (lf 13490503816) (lf 8265006131814288850990) (lf 13490503816) (lf 13490503816)) (node (lf 8523735143) (lf 76970377740300) (lf 8523735143) (lf 8523735143)) (lf 3195205))) (node (node (node (lf 1188972293469052934) (lf 107213927612460) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466419) (lf 837765197866680366) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 1071933684510515212) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 1044919782925271066) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 878294296917508126) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 9150593950447406153752) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 135805524607044) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 1071960072789721148) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12819095707) (lf 1144021519816441908) (lf 12819095707) (lf 12819095707)) (node (lf 12953575599) (lf 6862999535715749363752) (lf 12953575599) (lf 12953575599)) (node (lf 136904835916005) (lf 1044909887320358920) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260685) (lf 8707854103567829532742) (lf 3260685) (lf 3260685))) (node (node (lf 15503581351) (lf 1144037459983581280) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 8486457139288823463994) (lf 1695939) (lf 1695939)) (node (lf 8657952873) (lf 9445579719443640451084) (lf 8657952873) (lf 8657952873)) (lf 3211601))) (node (node (node (lf 147336437276676) (lf 125353990381668) (lf 147336437276676) (lf 147336437276676)) (node (lf 1548469) (lf 1144016569598197818) (lf 1548469) (lf 1548469)) (node (lf 14698569883) (lf 12013043760) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 990895278289027120) (lf 17114833147) (lf 17114833147))) (node (node (lf 50029859676187) (lf 1144001176099864606) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064438813) (lf 900814493943431196) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 129754385449040) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 8707854098070271393852) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10537345169) (lf 1135014320964337722) (lf 10537345169) (lf 10537345169)) (node (lf 12953575613) (lf 9150548923247225389096) (lf 12953575613) (lf 12953575613)) (node (lf 7449976939) (lf 1062924286098440200) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 1044957166320730192) (lf 3440927) (lf 3440927))) (node (node (lf 1044936279962468488) (lf 1144052853146370172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6376005711) (lf 1117019164847833190) (lf 6376005711) (lf 6376005711)) (node (lf 13577380159482921549872) (lf 999876089399083020) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 783713206245113886) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 990890333439754248) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 846761396367917082) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269907) (lf 1035911486507892760) (lf 1269907) (lf 1269907)) (node (lf 2023575) (lf 1135030261064368224) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 130849266098224) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 1153030364848504880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286299) (lf 878304193461829676) (lf 1286299) (lf 1286299)) (node (lf 139100906021045) (lf 9150422815860589019164) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 1153049056546578536) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002361) (lf 120952453726276) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1859747) (lf 125357748936804) (lf 1859747) (lf 1859747)) (node (lf 127007486189767) (lf 9298023798844391161900) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127639725) (lf 9445795890026731372552) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522871) (lf 8707908159957497610334) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 130854635823270) (lf 1116985076229275688) (lf 130854635823270) (lf 130854635823270)) (node (lf 118211661586583) (lf 1112497969007476748) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 891797393312874522) (lf 16980549813) (lf 16980549813))) (node (node (lf 116560313417874) (lf 963856091493089308) (lf 116560313417874) (lf 116560313417874)) (node (lf 12953526441) (lf 8264925054926368129048) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 135802974158916) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 1062977062656868400) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861581) (lf 1116999921649516590) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 9298275991627431346204) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266164902) (lf 693629114774667272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 1153049056546455620) (lf 3252619) (lf 3252619))) (node (node (lf 125356406571176) (lf 1035945575126450262) (lf 125356406571176) (lf 125356406571176)) (node (lf 15570903176) (lf 8264979113515059462196) (lf 15570903176) (lf 15570903176)) (node (lf 140203773452495) (lf 999876089398820876) (lf 140203773452495) (lf 140203773452495)) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 107214464483380) (lf 110511187435657) (lf 110511187435657)) (node (lf 417811) (lf 1135002773273673774) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 1153057303689166860) (lf 8120967193) (lf 8120967193)) (node (lf 136905641238713) (lf 8191345245313766752282) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910025) (lf 864777999202385950) (lf 1677910025) (lf 1677910025)) (node (lf 1126004373065261234) (lf 8264852999531353325596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338129) (lf 140749501890628) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 8191246184813662093372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 109964250529850) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 7822257249148155150376) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915945) (lf 7305757404690416893960) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211535) (lf 8707863110767084290118) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663433) (lf 1117018065000661092) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 8657952817) (lf 1044912086343778316) (lf 8657952817) (lf 8657952817)) (lf 3178845))) (node (node (node (lf 95118293082253) (lf 138551552508028) (lf 95118293082253) (lf 95118293082253)) (node (lf 417831) (lf 1135012668878323776) (lf 417831) (lf 417831)) (node (lf 53332555817045) (lf 135802974158896) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816747) (lf 1071960072789655600) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404368998033204142098) (lf 878300894658461736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 6862972507520915324956) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 130853897093200) (lf 15772475619) (lf 15772475619)) (node (lf 8658083961) (lf 8707863105269526151228) (lf 8658083961) (lf 8658083961))) (node (node (lf 15100780689) (lf 963877535526600768) (lf 15100780689) (lf 15100780689)) (node (lf 17248559289) (lf 8486529186987256873000) (lf 17248559289) (lf 17248559289)) (node (lf 15906726115) (lf 8560181037701221892104) (lf 15906726115) (lf 15906726115)) (node (lf 3424553) (lf 1062977062656868432) (lf 3424553) (lf 3424553))) (node (node (lf 7181033507) (lf 756690508969213980) (lf 7181033507) (lf 7181033507)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 1152998479011381260) (lf 1007715) (lf 1007715)) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 129754989961356) (lf 963857191340261406) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241820741) (lf 1062947927477813256) (lf 6241820741) (lf 6241820741)) (node (lf 8389566565) (lf 990876586591256602) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1144021517937393688) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1135043455203901560) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 140746079264816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 129749620490288) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361549) (lf 1026915282369413164) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 954873082634993692) (lf 106115557138589) (lf 106115557138589)) (node (lf 108203214782563847118798886) (lf 1112519965682810988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 130849266335812) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15369314467) (lf 138551888470140) (lf 15369314467) (lf 15369314467)) (node (lf 127008023044231) (lf 9150539918246993887276) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127393965) (lf 693631313797922828) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277117) (lf 9445804944504986124382) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 102263910064186) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 810742500590780460) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 135799081926668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040562678857908) (lf 1062934181703090202) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838725143) (lf 1026906486276390940) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 963880281621315608) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 16576544836) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513899808129212) (lf 1153051255569743920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 878304193998700596) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7822176178857304195102) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 8781343808202534502408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178761) (lf 990900775847329862) (lf 3178761) (lf 3178761))) (node (node (lf 6912598055) (lf 1026943869671735392) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 9298023803242437673012) (lf 876611) (lf 876611)) (node (lf 1076488969238724782) (lf 1152998479011119116) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3260743))) (node (node (node (lf 900803498022609030) (lf 107215269789760) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466515) (lf 1008905282241953844) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 98416626008090) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 9445723842328297963546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 963857191004717086) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 900812294920142876) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 1112510067527876678) (lf 8657838173) (lf 8657838173)) (node (lf 140204578824383) (lf 990895278289190972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953313437) (lf 1008908580441292858) (lf 12953313437) (lf 12953313437)) (node (lf 17114325151) (lf 9298023796645367906344) (lf 17114325151) (lf 17114325151)) (node (lf 128108474212521) (lf 8707709954294892953608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326223) (lf 8781713137456840015942) (lf 3326223) (lf 3326223))) (node (node (lf 89464347826477860678582280) (lf 1144039662764933220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925259) (lf 9372062987713613070400) (lf 1925259) (lf 1925259)) (node (lf 7315726385) (lf 891789697402585100) (lf 7315726385) (lf 7315726385)) (lf 3342685))) (node (node (node (lf 918828892453707914) (lf 878287699444989976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564857) (lf 123158725263456) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 120958292295728) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 120952453627952) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008792731) (lf 954870334661230632) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311901) (lf 9150368772665060474908) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745951333) (lf 1112511168515915868) (lf 64328745951333) (lf 64328745951333)) (node (lf 8658083905) (lf 8781695117560772362300) (lf 8658083905) (lf 8658083905))) (node (node (lf 15101075609) (lf 1026927930309902400) (lf 15101075609) (lf 15101075609)) (node (lf 1630403) (lf 6862999537914772619308) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 999873890375827464) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 1153051255569743952) (lf 3195179) (lf 3195179))) (node (node (lf 1342130966965370924) (lf 837755302262030364) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 909391) (lf 9150621013826612281444) (lf 909391) (lf 909391)) (node (lf 2007267) (lf 8781641047976964751372) (lf 2007267) (lf 2007267)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p35645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c0b3816d0166210442e803788363a8c74482a507e600bc01b83870eae051641087ae828301a471481471d6a05040a28c9f00ce36fc64d81f909ce3ab4087884302e605e4420885d054a0dac3d387a3103220bc3ca882d04f606e41148851046608bc2d6835d0d9e21e20fcc0691c52051c75a813f07ba0f5449284c90f1e2164163812d1cf107c641d88a51152020c0fc81f101e60f0c7e980728ec700e4471876300ce024465080571d46220426e8457089a114c75688e911be2374317865f084a196c14183ab087d4206033809091b31374751476391b200e601c892502b61d8a83ecfc50e911d8e01c876300ce36fc435884108a63a2483dc37b0d9300bc364806e9fef15847fb507988ae2102809c0cf110924963b18842910b103421f476380d238a40338dbf07ba0f34085810d021e41e473c8ead0d6e12640fa8ebf1d12106c107875b86f601c4364c38700db1d4c3d087b6807301a471480671b7e328400e806d0072042c086810f1cf23ab435b86b502c602c475f832904d6083c32f891d124a115c4424039827e327c64d816902ba058c43e88ab054a1b24410875720fa00de043808b007200dc80941f580ce07d46df46c980ce36fc3a584ab80de07d60178e8881f31ef4408875880db057483c8763193e232446286672102033c25584a300da0ffc364882d105e1e8c0b48163115621f41a082a506d501b683c87631192420406784ab094601a471483cd07ba1274756845d00ce36fc4628667107604fc64f8c9d00da0f0c2b986c9105a20bc3d181f5115203e41ab876705aa200c16f81690eb622ac045833d06d107d683c883b00ce36fc1e683dd093a3ab40348e2908ba01b41e182c503f207d47e5808a895701a471483cd07ba1274756845d00ce36fc83c88bb107604fc75a815909560d5c1ad806d115241ec0fc83c2a10322ec46483dd07aa130c45b84a71d6941e60348e2900ce36fc1ee83cd021641e23b1c76320fb0fcc7514763827e019c6df8763103e1d2483e800700dd1d8e0348e2907ba0f343aa8763010e002407b80f508ba0b1c7568e7920ff04d424e507d80ce36fc0348e29027e01b43c7815d03e901b63e187c50f8e207c41088030e921d5c3b3808b010e0004004806d03e203d20fac0691c52019c6df83dd079a1274756810f08ba01cc45481f5078541ee0348e2900ce36fc1ee83cd114a41e624e810f1d5941de3f0881f0f9941d6107907387f200ec03990719f96021a837c7a90f5620aa3c6c8190f191e664178798a0db0d6c117506b80d241a618b901aa0cf18dc05b506584762142831c85d10e21bec43c5061838e14d282fc34f20a941762858612a057191c15f902aa0b7191c2ae865ca0b317b42f185d71ef9415e323902a93d727ac37e89c6a0ab070c11750538c161af2828c35d0b7d409e81387110e1e25e24e7c70f139d3f560ed827b1faa1dca824c8bb0e0a23123c7c35920911cee39d878e84cb0944132504f8c9219bc371504d8e061c444c3504b90ea1c1c42e504980d2096c33d82dca08f1e9c822c819102d410e00e866f0d7a18d431b80b4a08318cc35e49cf8dee273a81ac06904b640d23bcc7791012206a81fc59b036540f63c58814939740f44e5870712f140f63828713130d40ee31b86bca07318dc33786bca06f1cec3d45035869a0b52819c6470c620ad432e503189e614d2817c7a50f17209c3c547918cf61b9a39ec73d0f2209ea816c7a70eef20643bb47f5905e1fd2815c62b0cb9201e40488068c1b183414c50298cde184a813c9830e2a271a812c0d30531408e12d86490cf6184a810c9e713d61bd44c14ab58e1a279a11ac66f0dc908ce119828d04692ac655a84511561407e0ca81d2a03b119c08146c3829e0534083825b05ae181414c46bf8d8617f435f501b84b619d416d50198c9a031c206843ca02f191c3168acaa02b096c16a500d8c8e4032809c33d20230dac13d8fd50f452da63238b68a01f192c0e584f90a653f4e7e987c2a01b0afc3178660a01718e428c5009857a07ba803c12b00f7019c03d50058db21cc2801c067043a0f9c03e47ff8ffe1ec640887b0a0030adc0f78fff851a0de27fec3e5027201ea7fdc2bb0cc50e961bf83a49ff3191c7fbc2bf0cc52db65b6828f0dd13fd615b82bd03153fce2fe860b08512dbe12f80c91f792db6324843d0c161b8a566c1c70a6d2b2e15f866095932b2c5648acd088a2b3a5b5c2c10cc52da6160866096cf2d9c5b78b71088a2daa5b3cb6716da111c5b44b67889611445b34acb958a2b1e5658447158d2b16225845115893fc6316865a8efb207c3be4fef86f6140401683888e6f01c43a687370f620e227f6c74f1fd7200c3ee47398e721e0a7f4c0e301613f9e23486128eff20843bf4fe580763f8e11380889fc302247e0cfc10efd3f7e23683e09fbb00d40264fdb8ae608940fe4fd98c56197a7ebc82710151ee640f87b89fab20bc3c84fd3903e1d227e8c03b01113f3e0f580609f7f0d7c3378fbe9f9b0eec0fe4fcb8e923f2640f87549f8f038414c4fc5903e1d8a7e1c7651f8320843ab4fbf8c9212f438c86e69f7b192c0e382989f770d6433d82d89f73067c0144fb78c9216e47dac1cf0a712dee29e854916f53ece0e385329f6314f427785049f5f031c21e4fad853a0b841b24fab89de147a7d4c19b0051) (ReplayFast.packedGroup 6 0xb1c0ff498788c213224b4c4610dae25a24c1c46112d31394264492589ce0f9409984610992126424e86dd11df18d435d48ed812e11b408148e9805601c2471c3c9078a237e32686490985237629385be8caf195c30948d9805601323b3c8030ecd1aa636b84c88d3b1a74354861291af0f2c1e285270b7523361b88377053122861e383cd105f097c12e8028905b13746fc47e589ba3e0a3c3c7e50f0d205e40b882d09ae13747c4482d902e3db42688f74902f136427184df1ec90e9e1bf8fbd05320e941d381c107aa1004014841508791e460f680e700c5132e0de8faa898f132c1e884c68de7032c21e46e78c920d643c846cf8c921b9a16ac097005109c615f81ee8453199c32186f10b661b2a0f8c01d02160b540f8826b01ca02c20f8c2d505be1bcc0f882710dda228446b88ed04520da43d1882f105a233436788ef0c86199c36585ad0b66205a466c6f303e2042c03388d8914309c40f888a102161bcc03388cd11b3061c0c488d581c60242466c4e909d6233408781471d492336033865f828e36da138c1f111421bcc01b8271119a03b432f878f12a225b438389688cbf408446a89870dde262a138c2d502160074323865f04e218bc05b48d58df61c1c4f748aba09a260c38589e683e30b54379810b03e209bc034801d066602c41ab829781ba05620f8c2d502161bcc034815503e2180c2fe827105ba0cca0f8c15302aa1bcc14b816302d622ac0f88733006d22ae00e810b0162096432382990cbe191c379866100ce024400f801503ca018c2aa872f03a61b5c119429780ce0a5c09f810b0de622ac323865f09d2063406a80e310ea21ac23f8db51a963a64019802b07e6021c468c04b0eab1d5440f873e915704fc37988ab006e13a439948ab8de622ac0f8c1f113962ad44e348ab8de6234214bc10b07ba0f3424e84e7079a0f74085849f084e127409f86f300d213ac0b58037052e0564148835f11550a5e01b86f3052e197c46848d3850609fc0ac48d1919a05ac8258870919b235c476870711d122a6273849c9143042c16a86f3114222a419c8069003a02c40718d31006603541018067118a366a464c033118b01c43a588210e82012a455c65f20c522a613782d4914b1d4c2b887a10f971f2c1e148a180ce01a46cd801d005634c41378fe891030dec0178409070e20060a287ce85ab042c1ee83cd00d2019c16a8e171b362004105849d099e139c7108e1d1c320fbc41cc02f0f5301c420487530f421f5216ac3cd07ba042c0338839093e1274379801d09ce13ac01b87a905aa31ac7388147084e412c423887102ce197c3d7c2b501610b56379806900ce04346148db7058e051c3d782ff11da0b544b647af80d2235c4a882d586ae0b523d4c06710720f3408583dd093a139c379816b0f5204346db814711ae0bfc47647a9879a0f7424e817d02d613ac01b84e7093e1bcc00e8c6b1ce2051c058842711ae23b438388e9056a197a379c3dd079a019c3d4818102ea12743d786f3100220e641c8111021e36b241ccdb5021a39ba400c06900ce2002379c7af206a1ea40b4817b02ea060445d887d11521bcc01b88390e3e115c4604839914222ec1ee806907aa132446484ad1ce20b1c71046f3918a1bb441c86f3057621461a983789083191c32f47af8f5205d40bd88408f5321d43d7817902fe1ea4420c01d04de02c23d7c8750f5e00dc384886a907f191c7fb483d80e220ee3a6804d0e8720443a14839a092230240bc23311a5198e32386629003385c6cd81131c3d1ebe1ba903507be0f34033887510b21ea4400815f0f5e0bb41788855109a087c0d685a08f5f211c1ba87a907ba01a41ea8e170f5e051c4388e710e3e1322400c86b10ea0f741e6849d108611fc1798e6e8f5f0dd43d4886b206a2164076884302e241e23d4d03510b201a40bc816d1086211c17980ed1c2d1e5611781cf0b751e0e3238fd88ec740bc132476185823f62379c8bb0de62322166c25305991b3e11486ed0f1e1c7446a88e90cd60b9c32082a70c2e0d943d387a910321eac40b882b0ca61a442a685470b1a233447381a911a108a619d834111aa1e3c47741f98f4607d6417882c83e3272c4c141418c8e0afc32e403988be051c07b4037828204bc01b814103ea00e41ea83dd00d238a40fc81471d6a13243c780671b7e0f3424e81f101da0434077883f1cf21adc75f820f0ae201c43a887530fca1e843c187cb03fe020c1e141f1994200dc1ee803907aa01a471481f9028e3ad426283cd028212642068c9d0992127433786350c261a0c0fa878f00ce36fc1ef8021003e22a403782c70ea239e43f286b710023afc10785710b2207c427e82330b7213ea0a0c03700d238a40338dbf1d5a043c0a088d911750506756803700720f541ee80691c5207e40a38eb509921e3c0a0816f02ea04b473c9043058e25b44af895108f60be44ac80af127907e601b87630281036e0368070806f050464f80691c52019c6df8c9b003a036c75681f90452042c0b5817d030202cc41e8881006e235a114c0691c52036c75681f9028205ac0bb88a083f3051c2738eb481b705040348e2900ce36fc087816b02fa06040bb887d1156228405d82a5067e0dac3d3881901221d8402480da82830504423803903f2058442141f98282211c01c8839193e019c6df8c9b003a)) (q (ReplayFast.packedGroup 6 0x43d488891251dca438476f820f195632bc88988e91ab2038c039810b021e38b4884809707b611bc23880b3016218f43098e6d0bbe3b8c879c19721e5444e77285710e92438476f9129222544ae2a4804ca253116422e8e2d224f045c88451259dca3b9c2e68e6c87271714263851b08560e4a88bd1171dd1448e08588eca24300bc88fc41f070d44560ca8028a223438477287491dbe44440878e2d0ae24452888c5712221447620d80b2a1d3045c874511b88da1aa288cc6d70e5d445e22c845b0d523b82888c13f222238b488ac1511dc2116c889c73506f63b12888cfc508ba03dc0078734a21f1474131510d8066012a885c0e3031523b608788ed1c59442604b8102a20f00ac03750e19dca04bc8708e6d0bc6177c2e68ee91dc63b9c882c4eb07d632ac65783f907fa3b4c770852708c21b5c26188d70b7610cc45486a72115440e071805ca2030ff477050f7805e0e1a871c42f16d9438677290f721c21d247e4813f21c639b246ec40311b943fe00881fca1fb356487dc033010d438677290e121ed43e610a88e8a1ef39b410a90f580e200bc76240e581ba039414c50e788060e8a870cee51cda173477385e31dd21eac770812f0e92083c3a8873921ce4382879c50d0a4613ea873cfc921cd43c6019822b011143be0198088a1db041471650eb9c5a43a604b80b2a1cf051c87150e580e2000404450e38446022a870ce2d08ce041416290df8ae2421611181fea09b07ac031502f8cf60d6416b4fd5844e3f42004c147007200240434fad804602c27d5c52707493d660fe800b01192db601d8390958b00cc3a48fc9011125a6044800b03f9209e7e4882584463f42410c033103f088c044481980563f52361c0690d8501461bd80508d5310143544811880a4132265c6450995203e3248b6c8d9b115c56246538c8a3eaa290c6450a41147e322851e870f0dec1c3438b86f60e2a1c2c37b07090e261bd83888c83190432946cb8c861b321cac6430d950e4e1be8394871f0df41c7426386fa0e4a128c25104c5099e128826687230df41c8480d86763eb2404c25b205d1fbe84283ed1eb11eae20289688ef71eac3bd476d8f561db22fcc8190bf11e8640c87ee8f0b1e843c2476b8f421daa3afc7a10ebd1f1641087c48fe320243f8480b904e202a3f6c82710491f8641387ec8f37209c3cd47bd90221ef239ac81f0e69004e40f80128f93207c3f045f9901a17e23e3c80f0bf10f0e3e383c28f8b1f141e147c38f920f0a39ac7c30785004e39a80129fa30fe47e847618c8e1d82114c3490451418632590608de7105437942358c9208d282dc2bf20b540c63259030a03b01a480e4b6b8c8e2daa7f8c6471fe13fee3238ffa9597191c5654acd8c962b32082c069020904060348100820f01a4083410980d204221d4c37f07510e861bf83a08dc7192437142dd84b60b7216dc25b05b51bae32486ea8dcb1924372410380d2040a20cc381083101fe033807e80f3019c03c46618c8e198232ec6470cb9196e323865a8dd3192437445358c9614d27dac64b1f6914e632585388a63192c2984fb38c963eca299c64b0a6514de325853687470dfc1d144fb870613ea03ec06700f93ebe3268fae8877193421d44438c9a110a21ec64d087911063268440a02f157480b4803883612623f1c8030fc5437614c80e521b709b405850d9828a1d0286bc40307c142f623290bca1ab10bc1e183910f8a20843dd50d3878a0f4424c50d1825e038c0c650c381c6430a05ec03b06fa1d043ab87bb009601340438089072202f41a381bb1fa9433e3a087570096021c866c0d5027e0612863c03d218d432e1078070a193023c7fe50c7807e0a62861d0c301653f5646c804b05523f52862c40508c2139c26250c3802e01723a3c7a10e8d3f5e34684868f2700d446c427b84f617e47eb8792a18307a414c50bf8c661b0285ec4630c2542ee00680fa8e6f00bc39b5085a10a0fd41fb8f7283db07b414c479784f61eac3cb50438e5e410c398476590421d9285cc02301692d6e1208b5aa16f0ebc2b350b5884a184a859c1eb036d42c63a0874b90421d2a857c38107c1428601590a09d8f3b1c3428ed091db01a44764fbb84b63eea3eec7dd10061eca72bc4530911368e72b8df90222368a72bc10d0226395a856c6790d9d0b6612d835705b1244e4798919047e244a21fc64d0c0210fa855c25b05b142a6309908b07060f82853c00503f924964b489248ff320643fc50a58312061415c8378a147103430950a183b23f72405c80b0bf1426e84d80faa13f047c04b80b6a13b0b1c72a47e9803206ba3b8c7e90ee1426e0068200a13300141005097858e3932028c02f0a021cda027c0510002013a84ac1132127107c83d4ffd80ce3ff2809c64d202542460e1823085af096c16b508f85820a62454c4611151423684583e0910b1934442508b8afa15ec3095089919a0a6432c8732a10f09b414c50859eb23d1c1fd8f409eb30fc41f78f58a10704bc24c507981aa02ca354c4e90d51413637084c8a09703a40f38064a0931b5c2e050438c561b02817c67505ad40861c186129fef13542434fd9856e0de24c5c3bb13153f4e07382989f13038c02f4d2583b234923cfc8030f3d2ad610982111bcd1d4e3d0875293df038c05949e7821a01ca3ecc8210fb1272e326843e9317) (ReplayFast.packedGroup 6 0x10147ef838322f945860438fcb00dd43ae1f186b1084e127a7efc0691fbd3eae24f81071dcb0d5c4044ec5805e1404736ccaf00dd0b2e2018faa85633b948b08e2d05610b26047807a84f70b24165827a9c5b0f9c10e807e995715d486b42b18562038c6554dc58d561e0a655c2b1195607ac1588cab1c5a39b46e28ec51dc93b8e31891969dbf041c0b58ed3893a053c4044ec58a26088c0318ec50032010401781b11da6080c8cf8fd09c5b37141588cab1cda3b1401783ab227a3b4a655c2b101c63714762837b1dc60ac48b08e6d044632ac76f90eb1da60dfc0208063234638b408786c9883e1b228d2c3fd028e022a8d1c069012e02c40ce8028a1d73f448758756995737147368ec5230a32ac76951a1816218f4059518989d61272771cdc51d8a00bc7368ee31dbe107c8c450eb805e1d2c0a2806f070e043c20d90ea9dc73b1465583ac995f01b41c44cab9dca3714736802f056245846558caf01c63b8c8d084030aea0dfc1f180b301720074011827307c242f4296850f09f5468620d9188a33f1d5c3a58070a33b15e42bb86129dcf0f8c2d24ee39dc639b42e98ee6a3130e1c3db875323054616017913d844646147e8510584c6088428d85bea1fb1ef43ed50a5885e0e4283cc7530f9535662ba8513231132a62b987c491db183c21e42b1a20a37148528edf19523b4c1588e6d01223b146ac803300564584501810f1c5a025c47687570eb205143a18ee1870e012c20d907891db043c7168d590066458477290f521fa3b9c47685750806149c77085bf07fa44f28cdc3fd21dd46360ea804c995332a476f4cad8e8e07543c94ca9a31a14ec1fc8d59005632a46568ec5083e0e1c3d681451f92209405e51918aea23728b9c3fd22e5429615891911b8a02448528d58a333065c29284faa32f0ad4420519581321062158cd59220a3b8c0198dc5005645847628e6d0122453c0ec822314a628c420d81c3201207bc15880b8a327008c0d851919b8a39b47698d59231f088c8c38fd0a31b35647718e6d2142209c39f518b84c603e47e85189a1e645f2882cdc51d8a0dec6ac802b22c2441476f841f21260e1c08787ad0f6e38b47e4875300e243f447691091dc211641fe873503e643ba882cd591b8a0ebc1db8091214942c647490b111b14296736803322c23b94111918721ea02140448ee7027e0fac1fe85750a4e16ec2df8ee1220a0d7427390a4a30f00ac8c2c7570e96460e1038070a203080c2d250fd827e054488090fca3031a7c309517f88de184a8bec3e30b4242be358869f217a42bc309517b8362008c059517986aa20228bbc5730e6945d685090b111d145ce0a38086a2e31d2c03a516f8d4a184a8b6c3e30d5616824b4c7510e921ce47e48968a2d720948b4c75722cf1d2c0395161825645828b2c74900e9458e1ac867b0dd545868b08ec4a0bb144482e5153a2a60e228b0cdc50216424c0978edea2bf13cc29947c78a0a1fc43e3515d9f9a43ba8adc7170d7943c61ff90f0a2b30f141e985a4a2af103421e5155815e06da87ac3ff21e9454e27e85a4a2a315d42d2514f83b2013486cd0d9070d45360748fc6a29710e4069513f88b644fa8a4c75300dd44a61c391238f721eb23f1c5130b491efe25887e30f7d43fe3dd874b00dd438631a86bc9eb31ee439f4ee59eb243841fe8ee107f23b4c1ff8ee71cda43fc1f58ee50bc6177c8948ee91dc605ac0b486d70a4e410c2be85baa1c339b477290e11b8a448c7ac83fd1dc20fe476983ff1dce01ec2f185df1dd23b8c8a3c6d711ad45060f5805ca2731aa436b9112a1ff3d641f590e11b8a019c6558caf07ca04cc87f83ff1dce44e40b583f907fa3b4c770837f08c222a424c83e10c6a15f484586bb081a449636b84c2a1ff3d648708dc507fe0ff477389251dc1033606480cd005143b67e480869eb343b487f91251dca04fc8708dc50ae23b141bd87c50eae3d6404790fc9eb343846e290ed027e43fc8928ee50ae23b141bd87cb02561e143e28757228239b41118f58a283080c03c512588ba116c71681511dc143fe8708dc51dbe43246ac8ec5005a3b94019813307ca43b409f9125040644e40b580871cda1d5c87f8145225b116424c841b070d44968708dc5222f04cc888c3e500fd43b68a083c91d8a0dec7729111224a43846e2857121da3564047912d224639b4111911721be07f4162800b020a38b422e87c50eae038c04685e3030a051c77484e91dc1445e39c87c30bc6445a8a2c01700bd43b6772911121c237140958e6d006608248765141a28a45046ac5145a1c237148a1c08f200d45068708dc522223b94095803300fe080c8768e6ca27f13442424fdf880a3f7a89ec221011143b689d8fe108b2117416290eca26f0f6c3545111a24a43846e28ee51dbe43241f281331ab2249477080331cda444489b913b844643fc3ab8088a1ff1dfc2b8822321fe1f1289cd0e11ffa371289bc3e5222200cc22c845f1c5a04141628fe184463f8486f4925880a249289ad12f03f944ce3eb8484a263431c02e512f8f0a1f2a896d0e11b8a080c03c9123a1c204ac6e25111840601fa87ac0331fc543868708edf21ea448c1fe8ee102a238b40879110a24743d48708edf07fa3b848919110a253178c2ef8ee91dc61b5c354852722270f6c2dd5111a1263b1287acee5041e))) (q (q (ReplayFast.packedGroup 6 0x1c2962c10b10051f761c387dd09054b0e28985a2a293121c3efd1490fbd4b060879092a57f1ab42d151ff88c213948ff52218056480a8d3c043234d049e0939220a57b00243a452bb821a002295cd0b903694ade03b821ea56b0b5c08352b38fa6102286bc37f21ad4ac601983f321f61d549445297818e272a733c6370c6a18cc94b8e6709264ab695480b6a40700cc1f9920300954a9e3e884089ccf4ab494b86b10d4e18dc31a86332562365c7338e13254e0354462c03300562312733cd9701aa49047bf846108ce00cc1f98f9d1cce051c87d87590e864a2479d52b181c64ab2957ca0d08a2281a8cfc107233e040a956d2970c6e18d431992ab816a4aa601181b2a54f080c0db529b85c6296a94bc6350c6e4a5c94d52a587f22db2951c5d91f4d4a7e267925aa53704bc05c52978d6a1ac4353863501c64a5c79d8d9701aa3c1494c873f1f924a6c94f8e13021a399c0b192a188ce449a94fc17d248211842338f7f1f3a399c1f9929d828e43ea94dc0d51b2e4a6439f87410e9600b40378e1302fa490423084671f3a0024733529983aa013a94bc6b10d4e038c6cb86b51e0a075406a804f0e821d2c79d802d1ffa384c038929584223afa949c13b017149ee2f285e11cf1426621e86cc96ff0bec18082ef17652ba65bf8b6515d20b845764b6596fe0b941758b8096c749ec5b2854116c52e76019909900992e665cc854717394a46105820d1b4d4a3e1f7928d89ae10225c4c527045e16fa5bfcaeb16fe0bdc5c4528b841e08346d64e47826a0cd25c8ce47172e2e1c1708b909c8f391c5c482ed1701391e17382f916fd03160a38e46818303140608028a51300b40255287805e01c2942c3f301114a0e1f988d1806623440445171826a1abc24d40099f8a3f241fe80088a17142c85e4ac9a34a2b243ab800322e139b60178e6c97cf032c0144be58a5a0ea2525c64b0c921712523ca49148e112c5254be380660212560c33d047e06ec9244abf957e2f8c560844b15852f8e227844d17cd2afe5f18abf08ae2f92940c3f30115023601d83f901192f3618282eb179949fe1ed83c90b41473e30e91cea4fb1cec41548238f32208a93dc54d0a862fba3adc02f0eb549e61ed83d1229f192c32485ba9f8700ec0198d4697ef00cc0264bf5805a453a5f9c5550cc12fc67e48fd0959346947e180388d9b2b243668bf1089a11245fa4bf197e6114c5fb46cd88aa1b342278bf099cb3f4467251e1817202cc12c91e0a4ef431c031527583d602425b0cb610a9215345f64b6196ca151c5b05273827e1312938c41f090549be3e7926aa4db1d343a587b10f9e0e1c204841b099e126a250c03b04c5126e24d83c9094149ae26e840885b319d416c46c78d8e12ca934c11d2039499e2368151098949963468488a4c71f742445261870e1f74242525f87ce01ea92ec02b006643bc04388d900960d1c05d82390376206292dc3f30811496626b8880a4af1d443ae80710002021a92ac5710401494e01a8390a4a3137420f840910020e1a927c10f249b00bc0375249854649222d5c5611595168e2d183cb0b55492e2368104839300a441781c9053149260ef902da05a0daa338c6710ce60f82923c3490729491600c81b4a48708940ff42cb87560104165524187ca04cc24c523f8e621cbc91ec62b15951cde1bd8736a47719bc38c86b8a47319b416650ab869a42aa91bc667072948d617c8264a4671bd41a08366a4630cfc1b342d981fe0b62917c5750b4d48b633786ce9fef116c7fb51e5828e117c8f28086a457118420283e0a4531f547e846eb86be1baa913c41923b548963a18ee0a3934724884477583b61dd4282522387b61692910c46709311dd63f08774a43f0f6c24c521d8b160e2290dc4e521d948663ea8408a42f11b490ac11f2211482e015920aa407480c204512588ce041a876c40522494266876873e81e31dfc3a58571041e1f14039807101e24262909c3c31fd6120a908c11702a24422907c6470ac9483635584eb093a0f6c2d0520b80e248263a592090f9e1022904c0350e921d343dc8743009611341c85207a1da1f32902c3f3240a10223eac75f0fa948163e68fc921f5480e3a387d4a4033c0c7828ef71dde1b5c2028461098547e68fc8262a3ff1aac24b51fd8f7a1f428fdc45d0f8947e629f8fdca3ef139424e508d86fe42328fac52b053147ce7e491d8a3e3005c03151ef841200cc86f822323db1ce43ae8084a23f00b488f51eb84120fe47f051e9828a0e1a8f3c5750b8147963af87caa3c7079c0f08fa923c3025414c51df85ae19f41f04ca987ee32a28eec7470099476e8ce85a4a3b300ec1fc80869dc300b477051d78ae21f12846c4032119475611181faa3a7088c8e8c57103f93b960838ee502053f8e1ff8fe2a39f0a8432051cd84563f428e5c49d093218d433886128dcb19ec1ac86e4a3930d5c08351c78fda1a428e2c44507213b9e2ba8ee6a38704fc88451c1819e11020f6c1e503d944ce7e29132a37f0fec39a51bd8832184a8ddccaf00e946e6212919ca36f10544e54123824646d604b8106a3670f84083867d05ad46c63a0874b220d46be21a8418a35b02642198418a3570694014510f87ee443a364c37d0d9146a600c81b299570dfc65551a7808a0a628d1cb4b0a9a2e728cfc35705ad465e03483e30aea) (ReplayFast.packedGroup 6 0x429601a891ea10304fc893506b890a0fbc7f592b2a07b1d343a18bf69f9b04ac7e650358f5a1edc7e4874701120904026412787ca049a7e6cee913bb49ec7168f0493b33bec99389d587fa021a4dfc41b21ed26561118fcd103d25f68ee87b68b87116c8df431b863645e22dec5c307a616f24b6d333207a473a4b1c3e700fd251604b8100926b0dfc0229114923f0fd485249078cce4cd491946938cd61a4a473c61f0cd616243484893837e16c4329486f85fa163c348483787ba0f540b284c88f3318642a58795855619023c7c3df07aa1e54119478d819e05621b3c75100e10c5613781b4861f239c18a889312fa21bc4ea836713b21c1c01b8799061e258c19d8243126a08cc2d6878d106648dc4ee835d045e0c9c0e189068f1b1e3c449897d10de27541b389d90e0e019c3cc821f061e1e3441b479986ce0f7c1e685a086cf1e3c43789d5112625f415383150f32069c4a293330f161e944b6896306761c441b3486f862a3b8c4378067003e06cc93a9230917f1e0c2d04893862a0f7c1e68067112622fc4ea933105762104317891f0b42087a48fc01d064602da45fd33d10dd224e18a886f1dc64cf44ea478f862a21bc16f878f12fa05d481a818102f622fc4b189bf11260bac4a28ee313291e3e18a878f128a3b8c0d389d50f330c9c483478f85c24cb2193c24b0e2200da18cc8070bdd0c563768799064e258c18a830f8f1e27744b689d90cce019c10f82df061e0c64189897d117e25141a081f1053a188c13287890e7607d441592370b9a1a4218ac32712c61e640348067123e0c5481a901b262a25f44ec893505fa08ec6d6820f1ce90c561938963123e007c0da906b26360c544be88bf03e2091411d8907126a070c3cdc355045d0c9e4378799064e25f49979323003e06c43cd9080a647019c991532f864e25f43cc8067265e0dd410f52398c5e16aa4cac45713a90c9e19388e7803e06c43cd908110dd1e6e437805913290c9e3cc8067043e1e643cd88e7064e1e9c3c682c52471491e30b854d0c81239e17382e105ca27644a288bf0e321c5c05489bf26722752193c33b058a1bb4033801f043e491c4738327128a06cc4068243126a0d7482a524780ce1bb410f8329128a0a741b35239906e0ca438b894513aa0a74999483793b220dc473c361117e07c4199824b268520de1938945053a188c132479b90de1bb44ee9247106e40dc418879b06c2239c45f8177137e1cbc196933a91cf0cec17288e68f331bb443783df079a01a42d085a50d5a406c4b1879913aa4cc438b872312fa27744df833b267622fc1729247106220dc3cd903711cf48e41b380ed054a239c0b18892a48f19b419d9247072a24d42d68232a67701a480d89630cda0cec437816f02ba224c47382a5095a1b2c41b903706d60d9c12582e1120e069c4a2479980d20f7c1e685a10d5a406c4b185a50dda21bc99f897d0f3222fc0bb816f26751e6619d82a705ca0d9c3d387a30f1a41143cc9341059a17cc1328641128a15349a1c1a7120d4d0643780ed11ce05ac0b1933aa67f0f7c1e685a10e4e26fc437817b26714cf60c0817b267726fc99cc45711254cde153861705ce19ac1b39335a0de1a42999c61d04c94cc639282bb0f054cbe00f81b4a65b0be44b1896d13b14cae09a89eaa48f16cc37f866d248d4c560349314a6530d743745327828e3bea96dc3550b8148c600f90bb9dc63fe40d9465f80d2019c32f8d9a92db01a418d901a927b07d41ca41f983f248c20fbc951127a0be44b640838efa3f140ff81fb078242ea040c0810106004c0fb8734a0fb117496d907d00e54c9624f84fd08360e2a4f5c6af0939273e4e789eaa36300ac01991b100994c8e18e821ea64313f4736531f8c624c7a8aec7491f921d4439c915ca05b0a8c81681daa63f0ad4330476787f21d9a3cfc329093d0c2e08682c700ea0c2c3cf874ea63b1aac10f531b861a40d298cc77703b54c5e38d84c8a62b0d5480a53138d6e169a045c2070446207c045800b01da07ea8b5c20722d521b61bf8381252d21ae436886b00514c4638b878290a30aec38f8850a61f18bc5b4530d8db60554264530b81f2443a3f3c75f0fcd4c2676682111bb14c1e0718062a60b04f497c530383c614ac80f46b58d6a184a980c5d91e714bfe24e849907c21ad4351842520414a761fe929ca5fb0fcc40f52fb8c26422c1c1922aa5f3086403f43bf86c60efa921c57324854bde0208060a5eb1f34979cfc923994bc61ec8028a5df038c03252ed9bb2082c766501d812e449c237901d25d7468421480b2a5d31f043af91cc9fbb01041d24f5989e614c23b4c0351fba3d6488743bf8d120c221dec2071bb108061028e84801f0ef400783bf01f60b1c3b48739040103ee163811101f54b9e04d814d02054b960988078a5c709bc0d752e1825a0dd419c52df83c206540d752dd812a037c05a52db821e03da96ccfed00e54b5e28b850f0c25488e1e49222a5ab0a84133479784a60d143cb51f9805a1f3c3e687d1028a1ee43a191f907114b3e80181771c5944161fc92ce8f87144c1f3821d22a11d9e01d8fc90f72441404443c38ae2083416383c30f861d9c39c80fb001a4952969c02d070d4b462718408a59f1ee47e4803b16da021c939c42b24e54b363a6874300664b2e2299288a59300d413152c7842a)) (q (ReplayFast.packedGroup 6 0x4f5637983a8a69303a49a447ff869e0de22c8c3890ffe16429e9c13f25414f4631c8428a79f1734729536f826e09bc7d6936e809f09bc09b80b9016e0354011804f03aa4dba9e6c42f13214f2e1a986e8a793172c75953c78b963a529e2c5cb1aa54bee34d86a725f54f0e9288e8ca78319f416d53bf8a5e0ea276ec7cf028a4b4c3e887430f9a1ee41f6925308923b729dec145223d4eee01693b987da49429dbc32901714ed60cb84faa7670a6432c8564a3ef11848fb53b18a4e0ea29d7c3850b0e120a9d6c6dd0d014eae01180b6a75302dc01181b4a36b047c8da53a78bb237a2405c80b0fee132a9d2c14525a54e8e7d886530fea1faa9d0c5df0b9a3de286dc0e721b54e7e2e68df4a73b0b2c9cdc5df1be14e6621480b4a72f1b5c2728730a72b0be44b6409b813600a29c9c25904ba06ca9c8c3ed07de3a3a972c21925c94e3e12f825901694e3675b85d11d794e2e06f809501654e262f68e12a70f079c0f08298a70b109c30953838242041a5a6c24504762d329c0c0df012a034a9bfc5dd26fb36e416593728787117408883c2a6f717742e58eb8a6f317742f08ebaa6ef17642f58fa0a6eb106c1c251f587561e448fa83a4a6e7172c6de53718bba36e2949d2930bb23842949c5e5059617ac705509f804606ba7d5c26f25251e7e84f811f07ca119c88b879f1f554dbe10c92e2a183078c860536d813604229b5c097024202c29b4c46702094d9e8e583e0a6cb047c4a25363a17a1a9c24d412388ce048a9b0c25904ba06d29afc02f021e3bc49aecfed00e93bc622e810f090d39761e483db0b4d38ce719810d02263972719ce33021e3bc29adc40d085101b603a806d070d4d6632583a8a6af0eb4030535587c616841ed8496a4230f1490851f9806a47e29a9c45f0e694a6606a9298a37f116c2b991bea6a3117422d8e4ca69f096412d8336a69b097c12d81068193032406180b0a697107c3ad534983ce01729a3c097024209bc05b517f88e245fa880ccaf22014d161f79250a687053c49a90dca6830fc4782533f8cea18dc83492a10d794cf601381aea66f09a40db53138c9a033c14c530d8d5a48b2907c64b241d4c2e1058080a5ab0f8c35b813511514ace95987cc90030e2440092749df7032c77d49078dea241a80ec11720390c2e105830aa3cb0ff48f24fe184123f82437c61f10dd43961f990e4a0fb043c83e4b7f8e0e4cda5b2cb7f16c948361f1920ca3d700ec8f55139880a44e24b6c2a112d903ee22e80faa4633fc4918524789d24c32008c703248d003e008800ea1c70fe487149e7842e279a8a5c0432295437e10490de912714f444944a187f2128230ec61d25a92f962018be497e718bc5f9517189d645c288dc1512235132e29f84caa60b0f9498252cd8e461d82962c0c7110943ce2bd90f28de71934379505b8c5a416a908c3d30b4d475613781b695472a8453c8707154541de1f1931283e707cc8d2505187e6138c4404fe588ce047424e4fcd840e1d6a783c34f046d3c063008840896741dc2594efb818e10dc9754ef38f5a448268dc63b0a31344610380ea9a0f038c8744cf5a0a216ea1b3c36719e913ce27985531f6533462738498992f00bc627c3f324a1258e03480971cf21d76137893501ca02c21b3cc9706ce17ac688436786ce346c3ae8963189e0fcc6688ef30fc51d761f98963189e094c2b68223040e421439c87510eba4392668c3e319a23c146834ee9a1ee4b14926436792c6313c10a83f304a63ba47f0873900020d9a4b1cef3192e04ac4b18d1b0bca33d2779cc9704063ba439c87511de6000477d9183189d3bee67a821d0bca346a779c2031dd21ce43ae881f07e633d2774c25304aa475276ec03525113b461f692c89cf3046c167814f020138d601d83f926163f926e7c513036102060408ee89ac70b04420408181023b425b6c7cf219d02067e68dcf005e48443e78e791de64b343a48e351cf248443e785d91e0e3bcc3dd87570102358c1f985eb1e020b2c76e803b23ba2db404384a91df54b367e691831b9d48463a58e791da23f346e79101805e460a867c3f324d53c1601792509de7176478380811ac617ac2048f0107da0b2c76e4e3589ba3bca4eec5d90561020615880811b9e04ac4ee4cb5883e44fa040c0811dd132ce01990ce93b3028401440819da200b404087cf0e9601c43e8874300663b44016804d048e39e2040c0331da200b404092111c6a0fcc20492c1099e3bcc4ec8efb08c232cc3a687430f624a2422992d2996713f465a8cb300de01c408582030b163c141f190eb093210948ed49d989fa3b44016837b094647944ec856d0b021d5c782874b07c644040385211a422020293ac3ef09a61022908c097022e13f476883f308124844101858b1e0a168c9118ee4a42300b403892cd0eb503ae20d875a810302049478efa81033b4401683890f6e1d4c04092751de50206768802d071239b43d6837b08c2484471a8fc907e643bc04380ef01d6020299dc21500a140861f08fef870240824bec1d912fa3fba99cc6710d753eae1f28139012e119c7d59214a65f00b4928532d823e025c7705327843a16a2991c5e505614c6e317865aa62b1d9c39f520b841e0fb490552b386fa116c1fa8734a4eb3f346e79107021e38d4919c46d2421477623084e7080a441288acfc9103d) (q (ReplayFast.packedGroup 6 0x20f2a0dc21d036920f6605825d04b2506c64c94e10a261f0c614939303aa20f410181b4907b00b4a06875b107a321c20d841f006231fc4508cd0a9c3302c016825b0c060a2413e825903de0edc3308c8d29be179c5b08c29193a13f41c487b70ea601c4101820b18d21ab41ba8330a83700b41f885d524a2327463f83e30d5613aca0d8c87025e47daa0dc02d24a231fc26b8409283650229fac25904be4fd2a6fc25d04b208740d747d58faa207aa6ec20728514d3608e934ca9a315d41f1922a9a3b038c9c74d0f8c06184412c825f01c602c49c7812f0851339604790029897096412f94dd183e3394625812b1fd13396666802f00d60fcc144828704fa0a2c648822329a201c43a485eb1f92343c67294291a395346a688c90a9bb5374648410184b6097c08c8100a9bb3334016825d04b20fcc019822301121d5c3ac81450e860e245fb84fd03aa06ca52fca6914be0bb454b54d584b6097ca6a54db90b22154170885ca9b3299452e82e114e1535e0a88108a9ab046c08054d3950616bc5444ce599ca43bc1658c1ea1cb1f3c3e6874b1f924392a68c2071895533e41387cca99b15d4a66526d805e39b4038810b24d9533610d9076a9970a241438b88a99323a43a48fc907e62082616c207040a30b21dcc3b924c142ce10d85132165296e52d8a6305da29daa63c067297152f609d94bca98b082ca1454c39f921f3493554c1805a313aa5fc44d081152f635b934ea9770f8c65554b986fe010441754b7853a0b843b1880c963b2c741768b0e825304a49a651f387da10248f987cca69b119c9a64c219816176461054b59f8a03ea9c1c3e323b61ac42d142d1812e0b449c154b38e661cbc32c86db0531527e27b8532a6eb18ec309509589fa4dd2288d0950561142e288850a959b2b347ac949ea96300ac13780350f26012c0ea80d5287d42de27e851b216d5296a52874ca6ab1aac9aa54af89fa4d52a56c6ab0b4552ae04b9382a9530aac0ed54a78b963c22613c0c7088103d610680f4984b309c6128298a94b1ec41c5502187e20fbc7034d1f8d3e1ac42cb90209a3b347468f8298a0a7180482954a388ca4b5aa4ac02f028a525235ac1090206046c16b46a38d461ad2306c6050c190cbe096826f065d5286212809901654ea613793a8a1070f8c841512ba2560e22a4fd00f03614d0e0979342a6d3179c04042cf829e0b3c9b453a987120e1c27e841b275152768c98ee0a9372a142a38a80a933044c364549788ba1222a4ac38909fa168aa49c3f325a1524635584eb26a94c861f185a31cba4c8424e481980661eb43db87b11f921d1c3e88818a91f133ca46c3f31071522e04b8117020d522601190b902de02da913d1db0132489aa43c3b90776426a9aed38b016e097c14c4cd188c204bc6684ff7805e044c9ae86891fed52161d7856aa4130fb490449f3950a11544f9548387b6127aa1ec02f287950a62b99428a86f50dc54a54518eb600bc46483f328a152063e792d08d871b0c884532182164c82a3fc097022e02c2913d223244d3bfea3d8efea8fb0eac1d1547b8baa020240cd10d07e6496c04380d5099e2062a3cc6b707c616a2a3bc607085151d63e692d0a8e73f2487754718fa24b42363c3ff08be051c363546f9dc6210431681b2a8d3083ca34546d86a61702a35cfc103fd51a62b79428a8cf1114952546587f21022090c1212211518e32586470ad150a60179428a8c30b74198545f84b209740d7545d9fa216c4250545b820e516604f8612a6374c6c16154578f062104317849ea8070964a0140f5858e495400680f4a8ab1c8c7715453805e0fcc10788c90eb651462298838a89f03549b5544d822604347255441822e510260ec3fd0e69306e60e8c1b0531512e8d384390751512632485bca88f116c241507988ba41e2a22c26f287d510e3a0875724b9510604b90dca87f3eb4971543d80e20fcc01d874910721d6c3dc91c4a87709b48d3543988a64432a1bc18d2662126a9a1c46725ce04bc0348467224e025c9a150e9883643a2a1ac3990d9950ce32386490e6150c610788e8845b0ffc01987490e9a3f243a18087011208b402540c3831a030c0c4542f85f228faa16c3ab285701047c4542987fe08ac4b4c96900e1509e8bf8108a7fb01c43a887490e723f249fe54258eb21ef487153fda7fa022297bc3ab25ed508e9a58d7ca83f00bca0f542189fa1642a0fc41f022601b2a0ec5150c6e06daa0dc7cf23d3106c8f44819827e061a116c0bb068e08b440c5165858e043404191649dd31d2c0a28ee8a83300bc24b849d0836042c036541788ce04a424e536b84de4daa9c8d391107150562738188a827139ca045411858e020aa07c3ef09ae081c41c540d87de135c41c540b87da20e29b4c11d26d10c461a6831110115026097849aa80f090451e476983b21da2a02c383032e00a2a01c2af053150062f58fa2a4cb044493253ff883e498c88f53fd801647429fdc09908514fe6273846110214fde30985150cad490e1639242a7eb04ac05853f38b7215929f8c41b25a54fbe466818ca7db09b405c53eb8bb235429f4c5d91f354f7e22d83ef06f6475c9ef53e78bba3aba9f2c5dd1d4d4f8e3268649098d4f860d380b8a7bf1f3c93a53dd8a4e44e232bc2992182195c2b253db8d1a044424353d988be475a9ebc71b0469) (ReplayFast.packedGroup 6 0x39da6e4c20b1b911be637d86f8a3130f8c8c453a18bca4e829bbc5e526ed4dee2f2937aa6f317949bc4b7f86762dfa654c37d195137362738dcca7f3143ca8251c9812e47228d6c46923594e060aa93f8a5ff00f49c052098c5e4d6a008c2ab002146de06794f08197032c8db4cef907a33ba05ec3f901792e262018b88a3eb04ec97f4393880a0e4a3aec12d0eb946ce03491b284f7094c13d43a7a34e0e9a8e5c3db239544ee104913aa2571d0c3d8912a9d9b1d249264477856211dc7664f038da216ea77ed4c325393be677c926a9ddf1f349464edb828e117c26b87be9ceb00ac90491069abf40bc263447788ee47d46af4dcd88c249024cac7b928cd11de23b8dcd132a39d223bc477192e3bba23bd0c91dfa373476d802f1cea176423b8f029dfb39d4a488efd0596176478154918bd639d24cad14321920f2c777899507e610242f585d924ea138477e8f0313ba020416592011db52656047812b00f2080c8648eef0f9e1f343bf8fc9132a313a23bce7507e611dc9aad4cf08114bf625489dc88ef11dc1f985ed01024804965c4d713b9480601d86d7080a462e2e085bb0442146c8c54477899e00ec1be85ad07e615b440f87570eb205143e287bd070e11dc952842b094a17b490051138dae43b42029112a3eb39d41589145805a3be41f9840900664bf43ab8759028a1d0c96583869df300cc1f987d49def0fcca484ef580ca45140d380b09dd701048fa4ed7827e051c26489dc9d931d2c5b64dc9841e081c73a4995800200144ca4d5da46638aa4eecec9056235744ee8ef929fe37242ee85e71dee02042ba83f31dae3bac355916d189613f4101926c9daf0ac4a7f8c971b9139c63a4874d0f721ec4250853d07113576a7f8dc9005e277477c8d5d05623bd41658ed707da39c4a8688390eb601c439b85e50bda133c20d874b09fa3bdc04093550f9e540a4eec9dd1ce15436a7f82071b91542e36c872eaa13087488b550780564822a82c1970a5a15daa81d26b1dd554063558e5d231135766ae809129ff540477b94f5825638b26aecd5d29ea53fc77b95018562179473854ff85620fcc1f183e71dd63724764802b24a153d673882b129ea179477b54f5a9fe3bd476482b10bb217b477c80810aea53d48018dc8a9eb144c2d2916d040653d2a7fc5eb056153f610e85a4a9f733d411754f98b7633d485653bda1ea4ef43ab54f787a61682a7ad34b1dd553ce88a8748919300ac10788c8a1b343648864ed3a5423b4c09154f18972455aa77c6850d1a020294ac217252953b6a768f331e7617a474254eda9da3a0c2ed8e88a9db178c2ef8f36a9d73b8c05854e981f24a92a0fc211283d49ce20f8fcc811b0f241e2808d24e64a92a73c45d09a2051c3df40c5818a3d52a72c01900c12afe2208abea9c717ec5b29386a9c30d3c1ad818a98031c446004bdd8dee1bfc3788bdc846f0d6c11b4c018e16300237cc6ef0df22f62308c28b0c2210f2a6fc2b70ffd529601794a500e9535e4698ff4a9971d343d8912085a311c416852a78f7a4a9aa48c4d7081247f487151898d564622164c1190591521e20285bea7fb085411193fca5eb137497a8408a8ef01041d284f300c1506e017837b08ba506aa2ec7570f765172a0dc7350e9230c2116c7491f9243d4116526982a249a29cac033223e44543d6511989d2446295ac37f075a218a94cc5bb0b82073c3e3c34f045d19a6356922e89e313c42c386690f8d47fe0158074824b049497c512f87c647fa27cc1cb09f214d23dfc3fd085e1efc9525101857618b43948840a1371c1c9ca480b8c8a13bc4055013812e436c03485fb16ca3fcc8639013015a037c14c9387032a06cc01486391fdd404e04b8ff323424dac214840f256917ee2fd947696cb18443018428961f043c62e42eb95522aec1758ab895d32ba45b28b0f16060b8c5824b0f85ea0ba45874fdb9fb6404c5eb86ff17f5404e37e871517bd3f6e388870f0dee2f6a77fc6ef14ed15de2bb84fa998302042f38efe98bf118487690130f5512ee8d48062896b12ec25a83e098970f8c355922e9863043c03749d580662752517c62f10811dae5178243145503c63b58785213503be1e583c906a60d34340400787e603c43ab8571041e432c03980050002001c04380ed01de44bc92a40f18e96432c00380f081ef1d9407b4c1b9ffa04ac824483d907a312c60d8c3107ce317c8a18c1098bf0124610c28904fa537c610851303dd31460988e2c983720f460d820718dd306e41e8c5100e21d443a4874b0e723f143e78d0f18223f6c66092751986306c62f810f209204b465182c7290e49aa824c6030c22096412f8429016d3f6e12c825f025e02c406a88c898a3096412f80030056304407180b1021604b4097811700e6328c6608c5f296a1d22620c0051fb530d61f990ee9847180c30884291a39306e236825b04be535a60bc7b9094130162029048907b312c687883d0bda17642f58c17180a306c289802d1842314462a857522da310492883eb07da532c61a4c2184ba0964a0d4c1b851209f40f794df188d3016144828704fa0a2c6108c1b0f86301260bc83d0bd617b46258d0f05120a1c13e828b2202308c60d82070a261d6c20f841b2922305a880c83d2202081c474875b0e9a106c3a1939325324e3a880c02f09fa440241ecc4b1a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x471a6d6c2b103e6350c734802d07e646fc3cf81f31cd20fcc6a1802d09ce11847fe812f1b5a32cca288ee907c637220f9c2b123ee39cc0f9904d09d24da2826c1f307e641346d6921f08ee39a401792511cde118475a83e301023ba4a40521fa3ee177473951f783e641346d691f707560ac47348e6b07e600bc928921f1cdd47de3cf81eb25dd47068fe92a483e70ac44ee904d1b5a0fbc0f98e68a267117401c84d32265413673490c91cde0ac482689dd09a6116c67284770bba519c73982cb1cd61efca73813f1c2e43fe071901ca09b0ac41f990c91cde1e7c8268e6b008249ac3e7814501c6400c87f9141238211da826c79f200e0f2c1f3847728ce0fcc900927a9de33ff46d648198b2e1afa3cfd04d10320ac4734802f0f3e313c7374e5788ba395c778504d856239a46a1879f298239ba3cfc79f1cd120660478dac8f3f41346d6808f1a8641346d68133009639ac01682b107e60f943cf841b25a61ec440c87d1030205a420492d109ae02044ee91f708c2100498b479f9b9a1e7c4ee8e17244f051ca78504da44e0ac41f9904c92fb0f244be522589d61aaca04841b24b139de8c4947b1ced41369128e6b1cd204bc071904d08ee0f8c0f989dd08c233448c4841b20a202020f9c37b09ae503420488810f9a106c7e48d071c2e07cc9a9504d8082177473983ab20994896912921f9cd248cc273921f1b9250f2913c06b0121489677b89dca43f0ac41f98e17005e487c20d838720f61d6c3d8810b021e080c3e88e6f07c654049688080a43f385c90f8e6f1703043c5c0521f87e600bc1f1812f28123a2466886ab13ba020426d946510721f3c101814522a5477e10e81b0a3831404739404b85620fb46a1838d2382012c6d6813323be102426792d109ae02044ee84611b9a462462f946708ed477e6a18edd0561012e1588edd05620fb420484cf238200b46358c6900961d0439f874b028a1ee403890f70712494c101841b09fa162c215940908ee0f8c358922680970ac41f68409005a00d4025844d08a6448c92951c789b602028e0c2b107da00b48dfd2511cdd462e67a922ca1ff0e1420f8ffd1cdd32be0168caf11d1423601d83f923153bf632d8ff10c561682760c3f30f5a1ec47e487b90fa23afe8ec92a50952102230cc6190a8e190275dd1c10de610ec20981088cef19dc37143b9883e0ee49284eb587c61184355912f093a106c77e4ead86f646fa751c00524a93a5e36d835b09913a261e5921e9c530aeca2b4dbfa38e20526aac37f0765347e5e182e117b112e625c91c09943183c3048472993f183c2ff842896f3150c5bc4b778a9a15042a38b76993b155c8304b978b5e2e5a64dc6f300520e7c0688440974316cc5cbc3950be22e1e4038834968b02041638e6292fb405416b809708e246ca255c45b07fa00cc89d4157805a25f201bc0371d4504962369215236a055c09291de806f3a242558b451d5a0f948a184ab168a3ab45d08eb507ca118409c9117193a00dc6508d55005a3344454841b084e4b4c3d687b70f6220643dc87470fa20c94886925b089a4a9474b837f0802347c99c4b45895653046aa808f22860f9c75f8b45170e3a5a5a2cba11d6a48cc714845d095604ac1f98b4524dd2e060178c31104741ec3a58b97211912ae6df882309563ab2411cea31d1236fc76083e31d7e326c6aa95031d76208ca1e85cb17023a5a64dcea31b7e3a240178c9f19360fcca2895032886080c94a8145010204ec9d4508d8f9e5192760cba11d6a33445d08eb508c23a8c6df8e89005e327401b8ca10836109421383870f5a43fc75f85cb1d821014846908b0ece3a5a87fce891b7e00bc20d8387028a109c2128ba11d6a118464e80371942467487f83e124561004760945d1d2d43fe2138ca1193a10948ce8ba11d6a11847448dbf1fde1a7c2d3820309ce506277ec10b20f512ae74494cb1b7e3bf4255509b82a605549c34efd97423ad408792331c5139e601590ff09411f4e26e84851fd61f4c92d4ba1a9223ab475183ef1cf238a45d08efd1aa92e865d08ea321363a5c0209143011e3e241f383ab26f23afa73cc097174204aca488ead1d46134c1f78e790792450c6aa80331d1210243e787d1028a489273cd127027e2e8409591c929223ab475184d3240a35548098d06974336fc01b8c9d29223ab45d0810f1c52025c650909b1d2e044c3ae808097432e843e7874b09552e86a488ba11d591d7673c875ca923524474494ff1b7e54147515491a1363a5ca868ebb29fe3afc75194912a1e135c902942d1aa9543e75180910596172c760550d9d46540c74494ff1b7e5416947940d0f9e080ca4a86b72615540e2ee8ebea9ff43246aa8ea3292253c626b9204a92304fc0a39490968b0df45a25491a54238a25a2d25f1689448e89190f6a1373bdc751506f86a20de2808d10517470f6c3b34ba1a4ea3a8a5cbc9950e912e1e2ee85cb1d762e061658ec0968b475c75f4823841e3afa402c80510460c1c1808bbe904720145cb83051701201617d82ff05ee2e1a34bc7f910091a5638582e706ca41bc47342cd90460b322f9c54b21350db634a85f30d2d0da632282a3037a404213ac36d04ea0da25a1c30305e22eca5a0cb4117422d0c2578ba696832e8c5a084a716892e8e25484ad17452ee617182fd05ea2ee2a33c5e50b96) (ReplayFast.packedGroup 6 0x251416681f10eda2a3c349476d832a0a3414a81cd0f1e2d9a349c48105e638bc0768a170482284a240ca2d0482293a0f8c607032a05c40bf80ad093605ec14a897d009607c41798b6715aa07442de8a8f14de293c2d98eaa859b25f40b2817102fe02b424d801502f629b41668d4309010b36303819502f60b3451c44818a8a03b451242cd8142181c0bd829510ee21d4014824115aa295a08ac2cd022a05ec4be8a6b02f605fc4be845114d1045616682b30c0e0a340bf801506f21bb40b2817b1166120431082f30d2620ac3b6811501da287c51048b382f605fc54b82cd02f62a422a2c9451c3d0b360bd80ad151a05c40bf80ad093605ec545801502e205944be80ad08fe0b345a48bd101da0bcc4a28e2e859b005423f82b30c0e0a341bc86ed02ca25f40568617059a22cc2a2895905e6012c0ec80e31ab52566056895b12b22ca45e748b382f61bb423f86170f2a20543f68a670d270bcc34942cd967e2d5c1a280ed05e619ac1668692802b00540bd817102fe02b45028a06802b22cc1598607051a0de40b8817b03720a544be80ad10a21c940ca931f15de00545b38ad515be311450789fb1422282456c8a0a95bf159c0d68ade802b0a3400a878f203d2bbe0ca829503a2210c5b348b38a76181c0b8817f015a038c98f88b315dd2bee23484c895df14ec98f8b2115ca35545944adf95be2cd457d8aef0472012a457c8af116200a260cc5130ac9281660c8a04970f16245c385ee98b7283c50886ef141931162ad931e83bb0aac0dd81dc985f4c6441947058a9a1e52303c705015a181c0bf817b02e2281477192ae98331144506460784b2181c14888cc97df11dc1028dba96572cb4595854b15c12dee5f78b7a8e0b05fc3824c0f87ce16825f5c3cd07ba12625b3c273014209644ec940507ae0f644368e16964f002c89a4a93a64611da547c10b164e350a511c10d1b69287669c8d29021a356a45dc04b022604446cd470592fa3704303829106a205ec1b888bb1dc6038c0858945015a288c41b84c710da289c5478a1d0e0a2a4c81d860b0ce210044e54a93951a2a462288a9e8e0b1c141798a6708a229aa382c47f010238bc38280ed14d52a3e7718a69152a2a6454784c908d640ec54b82f317d52a3e20083af14fd289e1e283c90991288e0858945144627744c3925f0d7e205c53482f3152d288e50a8faf0c02182c35e8a2314d22a2c5108a9701da12041798e2e944728742568aa108a22a3a50eca1d143f11445114a1595222a4c51384a7143d261e6d189dc91773b8c08580ad04b23ff424d90d30c6e261c45d81a1032e42f484186bb0c163ebc50a8a91238e277250aca15143302044ee84db056128565b38a149177042c05690d3130e126c31b8ffd1dc6038c45d8a192106087c35d8a150c16471c7d78b67952608dc5234a93895212b45494a19821602b424d863714323a24771825907ba19cc23190bd13b21aec96b84fb008e0e74587ca7f14f6114454248bb8102277426c80ad09362c3c30588ba961f18dc05686bb2106118c45dcfaf1521181e159940301c625f40b28171128a05fc9f186470c9a05ec30683791b8202b445d8b670c0e3ff424d86ab185e087c6e48a468c0f277462e80e3181e181c58784731962401c26883c505623b5c9024b67a7c6191c3268c1918ca302462d8205168206b40d38b6703b2483c6334c19a7c604340888c4518c62c3c6418c1924be0b1c682814723dd318e3268ffd09361aac6268c2b043e084c5a04c45988a3ff467f48bba7c6191c32688ba962f082c8b24ad5869e0734a0148bb91762b5473582c718c922ce45988c09627011420193be91772c4c58b8451162922ce45984511175310e6d28dcb022237ea612c19503612c3e6128c43161e32c2621c113021a318a612c2950522310c6128111185d28661e383d70931285650a82ef1431471e52482ef14d1396608681131cb146fe1e59482a15727e44ff82f1141d41368268a6d05de2932826c30705e62902778c2b11ece04447274a9195322a442578a209c7b38f4765810d1bad3b1e32386490e5539de289856a9ce739cc76384769ce71a243438f26966f2cdc38486f116612cde59b870f165d39be3bc94a896432b7c458854316522c8259acb2516220bc45774533926a14ca572cb350a9a15045724b3595ce150c59a4e6b898e2b544ee4e1788321a043094dc18c920d4ca014a9d8a862a725f7c53d0a8e2fba5bcc4fd0a8e2de25ffc20d1b812fb607183b697d71bbc0404b7b97da15045f54b2983962ca25bcc90d0a92275a5bbcb7716f62de45ff4b2983a22762593c48108fe2a2a56cc61f0b1216d49d1497d82ca05c41a6897d221240524bec3d107ae25f256bc34d05ad2b5656a8ad7164e12bc5984ad7895a12a45944ad595ae2b542538ad89b5b19d48554869814202b44ec886b10ce21b422288689a87283c546847d152d31ae6348e870b9639f2634c5e50b9a3c7a3cfd309042608546e04237846e084410b8eb0846f36dc1098e0483e7070c11b404b9cd236b44ee81f31a8600b40258e6f268a0ac2025c79f1de207cc6a182b11b5a27741bd80331ce611dc0258e1723ca1614a28404b83e6012c7358c6b18d24d0a739c1f3009639ac15883e31ce6385c0348467023a32ac73b4e7383e6350c1588dad13ba0fbc0a39205244a)) (q (ReplayFast.packedGroup 6 0x11ee384847a8a0b163c30f854b0f32206c40a87f10fda14142fb886e95630d84125876a8d8319d436049399562114c22b8b9e856724e4383893680cb079c03294e5056606ba04dc069007a026a694c34d06f134160978e9891271e2c133447b88f60db234bc70b04960d922f8c53d0be118662cd90be86d70a9c1b590470c3117c62d888930d2e17c267fc1bd03bd336e230849c9963469c1d44c998c5e284a3cbc01d016102ee05d8796992300940584c8d855e0c741bc4c8781ba0052641c5bb039e170263fc4f90a6a0e0c0144c798aea16ea63ac425084e42a2633c75517ed142634c85a083fb085411193fd0ae2001400081fd1f82207a283c5070bea1422603cc071a6d3196356826f04364b82631c02f29964b1a62ec21b0b4529b689190e283e31adc83b8a6d03e1302613793ab17cd301e62e8c071a72044c699826f0436318c6a086ad25c1301e6038d3b0bd634c2603cc09180e042c62e850b1a82318e2f68d3098bb34c42f28d3c93d713ac4f5450b8a16462262cc3752231142e285920c988b175401b4c418e961f3c9474bfda17a4d9a1d0c64d0c960e825fdc5e510792f6e5fd8bfd0e0e2f6a2c9c5930b320f82614d38f217a0f8ca509181093d309e15782b70365302e12583d7004a212c03b88a305fe0b9448788f91dca406a601c3c707b2169208acba3043604525f3c21b062904de09b92f88a2b0f641c18381079e14542a88f030c252f8631a842897a31a643528fee979f0f641e385a697471a843598fee96cf2a448a948ef8ce223ba5abc28d04fe07ba2dac1bf0b6a194a1fdc45b07f6484a199c2dd06652d26230932a967f116c60e4b3587e6313c9358001240d2ca62b88c1c964300b401a804d0a863b42577c4d308b641aa56fc4050f5a2e8c547478f8ade0fcc107822b12d20014000878f23a12b668788759005600cc8954ac580820eac0314a9180660fcc016903481ef03dc3ab4a8f8f5a1ec488287d1099e5192546c415075129be04c8a6e951710cc1d44a6f827609bc21280b694db0f6c87591b894d352543e74a6789ca3ad2278c61f09e1055e0198156874b011429783a4949f17649d18ed0948f13f48b64a3b80662fdc3aa8fe2945b00d498a804c944b081c6209182944700bc087845d24c128863508612943f27dc1258a00942f1c5c9164a1385761972505c2bb0e5228ba503c3532159281613792ac92fb188c91a495b8c5e358a4acc71b06420de2068c0d117cd03060608014916719dc82785a690f30f04268927090d720f465d4847892210a2417c48f08511f2e2b983f70f9520ae2b783ff0f951db601991e48b0b30eca638cda8737116c269914885933f2c4ea424f8dae410a080c5dd020103ce0798289051621ac0238c79181631d4164883d04ba097c0e28c6f005a172c2b88c990ece1cfc3d68bf7071248740ea858910550406016943d017a051490e40f398f20404614876d191a21ac60583f301e6097412f882f038a43bc11088dd108d03ce080886b012231e41f98c0b006630a441e876d0592300c127825b105e021c09f88b318b24a746438c6f10f20dec2738461098a0e6c532945101e616143e2944291670404614934d10f120be01987570eb21d2c3a188e911b2080c0ea945e82031db4646837f10d6302c1648c79107a0a241438067105e00c41f9822f0b96178464c80370a4e16fc2de86d707b6321c08087571f9205143e6840924ea133c63f924127e231ba080cc7907e621ac605929d010e316409f810090d731e441e88b304ba09640f581af040631bc9c984fd1a3a20dc20d810b0256529461442c9859231e441e895918ea100c4354959871a0f541e782890516011c41742c998f220f4164840510d50b261ea94b918ea0f3c417803118f220f41e28c870ae20b24459c5dd19190b2663c81eb18de097412c81af04060df48f2943d18b20b24614487998fe31bc849810b209121ae2e58c9890d32f746008be08edb1db464885dd18f1219e2f080368edb15fc3b64865907a336a3cacac511d11da6015876883bb185c0ee86ef0ef620743ca4847844608ac64c483784b2097c7f4482b907a4e4ca108c6e8f1f3f04942476d907a31e2349cfc92509182e53082e114d9181e1a380bb0e790e4601983f30e821eec3e7910d297e0e422b4c2471d4d0e2e104820f1b5d036e01780db071515163408fee88db11b4a5542cd8dde28ea0f8d1bf20ed07361a986ce838b0f7c97841c187ba0f5c014401584de005208ac3c707b216a200ac60702fe05ec00a80ad038207140508115039a00a4435887108a221920e6c02110d104560f1931e802b0acc303828d02e205940bd817f06f225f40568259002a045431b871b032a02844a281cd009607c42408a150d2621b402282cc89033884088810d1d4a3ff46db41f180962514513807b19a222ec5118544839b0a34071816502e225140ca83790e4a1c6c0bd817f052a07340f882cd234e07442de86930902131c51389cb00f6334430586c1075e39dc5b18ef11886176471944818902038c4a28c2713ba0bbc3b6925f075e15a45b193771edd1db64c3931d148d1a4e2518c2714290b36435802900ce20dc43c8beb108e12b44c341f190a6090442541cd851a0a540e6878f10d60724433845110e5045600a860702e205940bd817f12fa02b424d811510a2) (q (ReplayFast.packedGroup 6 0xf641eb83c70702212c15b87e3256a0de4148828706a60d3446a52b58fc62f3e10d8bcea4ab0f641e383cf0b7e154c2d048d58d0241742d047e390960adc15e88d506f20c941ec87e291ab0d4c46a81eb2662045443dc09110e61bdc43d484ba4aa244442581150dee4cc44865255a4aa212c324835306f22e8c192945ea4ab212c15e811500360dfc142827d05760ae45d1890d0dee1c3c488890524aa06042b5805d075d212e4258114a4bf113c441484b921e1c244258904857b045492f82bd256a0aec15b931d121d4ad608a91ef256a4c5e47d92f18e16243a15ed25f262e4bac7418cc7199204541ec83c7070600841e78025215e2e8c76583630bae3cd42dd866f2076438497888fb057a02d2978c025057202d2977c5030fe61cec132525fa62e497c08a92eb1d06331c6648ba31d960d8c1e783c707060f6401090af20ae4bbc4c285d723ee1c3c79a866f12f64bc436790e1096e25d42238976a5df4bac741811507b20f3c3ff85bf0bae3cd292fd2eb1d0604541ec83c724be169c2d0922523de4bbc0d49322a5df0094646817925dd4cae087916a909706044255323869e088c47a531787060dfc830853505024c5c487811524be4c76381890ca62f146c9758e83198e332408a8ba3263a3b2c1b19316a63b0e0c1bf864b0a6a2e8c7ffc2811ffd4c5e1c1837f1302418447d5315896e10ea984c9e10a8e274a978c3d907060f3c1bf8d3aa5df05fc05852eb822a17a42f38e7ca56b0afc92f52af8c924ab63378fee92fb0a744be52a79cf6081c6e8529586fe49ee02c83b08a3b0dfc65b851d19a90ace159892ea4e3416c0d7526f8e1e261292fc3d9078e415c32e862d0b4149561ec83c7070600841e790af0cde4102929d2a70941489691289c90e062732912c7090e1e27a290fc4cf0f51487633791f7a3ee481e37f871113d947de4c686f7130947be8ef89890e0626128efc7110e1627a28e8c711139146e6439870310ed1f8e1e387e28c0f181c70751b187f207f288ec99d0896264281cc88908ae2672468c02b11a13e9e2a08543121939e60e3853892832504176895299d324242a689d699cf339c17182e71251339e48c82f11311335e66b891905d2250266bc2e305c2245262ac985110e113c4bb4b67848e246246ac3d9078e144ca7e411590c60dfc08a853b11aa023c1d88b67006e17ac2ef8f7e96cf218c10e8e2d123604640988175010225cc17182fd05ea255c4cf90691285235608a803711aa181e2f58df6822b0dfc46a8b671bd6181c70a8e0f10c6024462b8c5519ce00dc0f581150bca384a08ac3d9078e009c01083cf185204546ac81b3211a40e42d04b6799ae339c303803710c6023c6748e79005a0f641e3821d16cd39e66cc87c31b2533a6431808f19ce00dc67485e51b2d33a66748cd719ce181c01b83d9079e00b473c8bf70e7e17943b38fa69cf300b454883870712189401d83f303ae17949d18ed10f821d7c40f4ce999ce181c01b837f1eba3d8c3e185e51ec1339e3038f7b1f02335c43188d51bee023c6c3802d06fe3d2401b87c31efe20943ab8759028a1d0c1c48bf709fa075446a8df706fe3d2401b886307ae009c01281b100ee08648f58081058a041c84e4607806e335c43185ad0c0e01240168091147607542ec91b919ce17347bf4ce7804e144c8ef4607806e235443185d91b0e023c6fb41bb8376181c3b981da8a7f46c473c853f1cd92356673803719ae23545f8c02f070e1d6c3d6823d17e1235666b8ce719d2208c08588d5004a4472411c823249933a66738cd719d2042c09786c91ed933a646a8cd7004a02cc058841b0eb609bc98548d580d623544314ce786fe3d241f98ce919ce00dc66b802f00420f3c2f58f5d0bb249442f28f631ea635647b04cd98a26454266bcf2123a2377401b837f1e2a0fb466c8cd710c600841e7803b012245ac40f81fd02161d5c79d874b0efe17ac5128f371e7a356482351d1806e3c842f294f51e75218e8e8837f075e218a8e8d2b50036038c8a051c786fe0eb28dfc5d91f4946e67bd85d31f01467e0ec8a3aa2cb26244a682e112dd454e4c9844508a644ae4c8886d1111448e3a394b0a1d71134225889a935b269c4d690bf87020dfc22b844b11164a5c4d150a98c66146283bc41f144541c683589b90892226a835c44708aa2232823c381004a038c9755035805e08448388070a03f1bc44c4500d81be452a7f4c1a100513f2e020947c9f8317946da4b1d8bc2175475e4b19963a0b8417c8b189e0701a423394ba9de31b443404e6b9cd6467a695c497015e1272624c0b927f602c2623c26f043604b4a1f4c298a26375c287851709fa37c46148dfb083e0e143d887d1219d30a66248c47217a04bc8c48e0f18521ec43e89492985304bc6248389070a00b420d8d2b01c630a276bc5ed1c1d3ad601688009cd7097c04f92d69c6705349b64bf580662fd21cbc3970a6138be26887dc9c43179c01b4e17990640c42dd4da58c96191c5b14da38e4a284a6b1c46b25ad35066a08a309ab705141c84d5584463a1a6a1ca830a8628c26a0c54d150927ce4f98a7a9453501c5144d3b851a14d467a4d39a01e457c0d94d33a63e403405a4b9f861e151c4cd486f8082074429a45f787fa116c89d427789de1fe42fc82770ca5163e337862b0e2e1aea2a5c49521c1) (ReplayFast.packedGroup 6 0xef2386c1150d0601ec8f786831dc601ec11294ed0e03045401382bd12e615840d94165864a059235cc07b23dd12561c0837f26290c96385811482cb01f403d8225022a009c0b283250d7e0cac19681b50c660ef690e86b8864b05948ef811482cb0594133431d8fea172426542a98c5e10a2133c2250706099c31688d50a31099e0138ee3036620fc4cf416580fa089435f832b065a009c31581b5070614642ae933c80fb01ec1128115115a01f40b288c304ce1c3438088c7119618ac33786b884cf059446182671dc6229a133c8bd004a09840588165118601ec4568115259a1c2c463416580fa01ec4568225022a1c1c38986fb118e22f4465923b0c6a22d422a887f117a05f4422407d80f622b408a807d0e22230a03ec07b115a045403e8715117901f603d88ad00fa4b3443f848f116a0f5c1e3838106fe515c14189cb089222e203ec11507ae0f1c01288c7093e1c1c461895b29d501ee03e816502f2009403d835302fe099c1bc41bb855206ea03dc16502f20f1c0c0807b02fe01f4112811507ae0c7435f8e290fe604541ec801b079e1704a6f805d10f50c760b28179004a05fc03e8225022a0c7473989f10dee02cc50589e8863b05e41e3818107ae127c50591b882cb0594192831d00fa089408a86bf1ce6273437e89f082cb04bc0b2432582ca05d40b8807d044a045491286bf092a0c944e4889108aa269a192c70f10e50c7603e82250b1e0aec1e3816502ea04541eb8a2f092e39cc43b4165822a08943f9885700fa0594157837882cb045411287f3004a02c415c807d10ae0de203ec31d044a01f40b281750716213a0b2c32500fa0dbc08a83d7079e00941bf80b1016e216c0bf80e302ca256c96284c5245a21ea192c07d044a0c84192838b87160ef47424325822a3b8c3f1431d863a0c8c192885b822a009405880b702fe256c912485787b20f3c425c34f28d91fce3f985e10b923c7a3f9cf1d0baa3ce23f5c58912411f8e4948703124d1cee0bd806280fb0f1c03e4329a5da083c5ff429b96f233a2133c2af016108969758225065204542f68f1a846305c402e422587b20f1c11285130b41089611281d50462212a03ec07f02ea01f2118c231266208c41928fff044a07542cd92eb0afe04541c183cf06fe15943f1853923ce0d3c3ff8c8d05361fac13389df0dee275a133c6270a0e1fcc39d82668fd7252c37b894e8fc708940ea859b241e08c419283d9078e0e0c01083cf004a0d4c3378c8d06f209f415c90af21c202d2118c329046208940ea81150fc61fac42b885b23ee19248f782410bae2e8c2cd892f27e6334a42dc6470fc615fc993823110ae04541ec83c7057a168242bc7e325d633246638ba3179d1fae194823116ce08923f1c22503aa1f8c3f5884b804e373a3f5c23106521f8c48c92eb040a3b2a3f1c7e3035a0f6442587e3065208c411292eb0afe04541c1837f0b3625fc12085d7125e141c3f587f5099626047db88568fc708940ea8027207e08940ea811507b20f1c3f18efd23dd214e15882c71c710ca61ec83c7065216841948c7318de08940ea811507b20f1c1c1802700420f3c8578ba310a606cc81d866f10af3b8c8fb485398de31cc5d183cf078e0e0c1ec8021215e0454429837906a60d3442b485385760abc42948579cd20f641eb83cf004a0de43ff83510b82042442b4329a5d6144c74142bd92e6156c8f74231a5d604541b08231057a3a0c194885a91ab156c4cf485b84622352194d1ef0ab61c2c4cf42bd8496089211ac025016908c61128115057a08d412c863704620ca47f7866f240d0ca66398363194908c612c836103aa0f3c1948ba30c960a4414a864918e631e41228231122508d615e8115046a0d842bf886b174619248fb4235844a045411a885b049639a242dc2bd022a0f641e3838300420f3c1b18c73215e214e73f838109be2f841c0802506fe02d405b929702e627244d6882f888e26ca3f1c0270a2606ca11acc6f06c6328a112c235044a0af6315864707b20f1c1c1838100420f3c01287831dc61d8413e90af273108964178235044a0af4975857f022a0f641e3838306fe214c3f18fb70b4a159418d81a70e22275c4f0896b129613bc14e82e10c4e4bba3f1c1150fc647da429c7e3022a47dc11a82bd0afe0e04324866f10d64172417c7e311f608d408a882f10b647da417c7e3046a23ec112811506ba48b4417885b130920be1c0870f12f612dc4bb844712ea0ace31a882e846b1f8c15e811526461f8c98b8114844b1f8c08a822511f64bc408a87e3044a23ec11a864711ea18ac37f8243122231bc956423591f61c4448642258fc60af408a8853044a24bc11a931d056508d608a86ff127619241ec83cf17460a1c11a85bf0e22155c49b422590a61f8c08a83d9079e495499c91f70c8e2e8c2e08c6f044a334a99cc57f0c924c9e4358ba2a4ab0af492a8d54a64747bc98ec3d9078e15742d04d5584563552496c5ed0561216e15f878290a70af4429851310b607ac1ec83c70b4240bc12d8115101219d41488fef0c5621ea42dc3d9078e009c10e807f264e06d416cc2d9267d214e15e87e3078e214c10e812b00fd214e0f5851307b20f1c2d281a710a5215e7438e1904560b1c49648538122217c429885b10ae090c1708e68a56b144c46ac3d910970f1c2d047e3857a)))) (q (q (ReplayFast.packedGroup 6 0x515405a426591fa218c32782650ad6265c282899f13ae1bb438c87991342253c40984cb133114164cb854d07b20f1c341829f0e0600442c485a1103a40dc505872112e617cc282887f1286246c4ab8313205d282e4d0894f11e226642d78fa084cb09944f5c86313af045438889d1830225ca132c26512e61b060c0886284cb1bb447e82ab0a9a0e0c1c0824b01e609944cf86330e3226841a089a7103a40dc1b289d717a2184c34d82df0c6627444a181ad0d82246c171895693af0f641e7864b229e518c68985af1331274616f863305c20bd44ab891b0b361b024d3c6410c360acc4c7426586c20aac327838307021a0c00888c70e5a205440e878b206e21fc4ab867b2046232c31c8943131e0be4132491385c6012a423c3810c72211a475c44708aa44aa301c53b07060dfc301863311d6244a4d1c62b255e09f4988489b87060dfc44d498584b218dc309497185ea245a4b5c66f0c56456a4adc4c902ca2232436c2b110da09d249ec2e1101a0ac4436c4770f46172c49e470d858e3872196c32d24de25ea03ec07d0e1a25ea417c873135a21b4228882e85670e0415949598c6a4aba489c3830702244c14d864b129e18cc814494f87060dfc47885308ef316cc3bc494b8416012a4a0c29505122f4249dc9371d3a4e847bb4937a6ee4dec75b44cb8fea16bc265463d870218f4214492f8b1226ba490c3d9078e16840d685a6923300bc8dd49139f4e242c2a689e084f309e48b248f58b12243a478c3d90042006c1e7802506fe320c63f85ba91d7418445e48d58a82249a465c383070209649ba427984f22502463c6470c921cb2461c9d7112a113c4da48bda61222b629e854113ad15762ae88ac916b0e0c1bf8e789137071c2ac853491230a0c14981ee90e726b4439845508a62722439c89110e6226a446c8bd111a22d444548bd917a22d422689a6917b26cc22989a291731324225c44b117226cc22b89b88897224444d844b111913261eb8381079e0dfc21d89cb019e132245cc44f089a272245ac449088a2242112c225053e2622456c3d9078e0e0c31681a90b4e14623f5c8a70fd624a2453c58d0b16276a449c29f0dda26744ab894305da25b23bcc5b113c909e617c82e7127d077e15188930f4e21fc13c896b03be1de4008487f854621fa13cc2a304f206f434b82e712cd224e82287770022077c0de89e090ff0cec173869690f714ec14f86ed07060dfc7da854f0b5a265c5c3839490ef0cec173836486930d245d0458f8516163a03ec4cf00f921ce22890be90bf0254806485b8bda2c72284c5790a11215e10292428c5304d44f542658c520992427c35312b121162728b488f970df43e547f785fa2d0a3f9c6ff18011f8e01783888a1b14348cc4045808a4c0a3d7c62b1b450e9620183a48e270d4c9eb429f8d060a7a05ec02b017908b6015822c8e0350cca5946b987f248022c7c283289515161e591ca89230f8ca8043bd89ca317a1a8d34d26850c961c1837f19390a7e1128351022a0a7c384897a853f0d44112832505520a7c4c6849512ee163c4ba8449110d0d46192835102f20aa4012817f01650d46192829f07ae0e041e7837f09220a3c143835306a20d341de836f13a225c447884c90c62110c4a789bd05da4bf2248c32509220c9415d83790646323442d44919dc61c02192c3250e060452186c34d055e0c341bc4325844a261408a849124490a7e08a829f064912460c08872877b0f641eb8291069a1512192c6f70de227a214fc115064a0ef415484911dc61ae44a686291ff6440414f899e8d731bc408a429f907e155414f44918de226ba14fc1150de2276c4a6890f13c60a7c2d784cb11261fda1dec6f10dfa2732192c225203e0452112c361022a08948f7431da04625ba112c325044a267c2ad91c6844b0c9408a89db044a0aa44d78625133e471c41f853b0aaa243c4f182a3049606f427781db0eea0c743b942a9804a256c51787af027b0e0424882a880fb1c341de407b827a01ec03e810b004a02dc4ad80b0844b1c2c38a89cc827b3b8c03dc11500f647bc09e822500f6045412c8637255e47da2c7c17d10bd089603e810b00f60454012837f016e02c49628225091e1c444bb844b12f5089603e810b004a02dc0b2c635070210a209ec07d021601ec08a8025130a1ae409e848f016e045403e807b130a1ae4247822504ce042c01281650165099e31b8675062e1aea0b2c6b902160f5c012810712d60b941378e2b01da059c475413d87022f84112811500fa01ec4c286b9021600948fb9067247501f609e81150e22099c09e816500fa04542c784930d731c544e4458f84ce1ae215ec3831a35099e15e813d02ca01f4112811504ce124c2c7870d8e2a1bfc4e84267827a099c08a42bd827a045415e82678e16099a380c02724e206d235cc6b902290cb638a91d0857b191c0b2838307021a8c13e8782827b01f4013813d057a1c04195832d03690af615e870180f604f408a91ef0e1a3b8c380470d804e42ea15ec16500fa01ec1128115092625ec37e870f131a163c4c2413d82ca01f403d8225022a04f415e84930c661aec4bd866f077b1bf44c6413d80fa04f419682bd80f6089408a82bd29d904f603e816500f6089448c813d0715059603e807b044a045401381650e1a262435f832b065a06bc0da863320b6) (ReplayFast.packedGroup 6 0x22523bac47f00351d8e0e185be8de312b400d447b8036218c23d86908d2f156c2d0469190c600940ba80b28cdb0e0c1bf88bd20c20a6a30cc38106fe20bc4d688731392111494b89b88c070e0c85445ef84960da22dac97b0496241211ac55b0035045602c81ee80fb08d42da86190bde01f408a45ef8b6a08d400d8863095a015c2f786ab12b517be00d82350b6a18641548863095a01643158519272617bc34d86028a330e0c2ad85188c9f096c33a85ee8c6305d4431461990c605d430c462d88ba44ea30cc01b004a186423f862d0c8e02c4132869b1dc518b62da801b08fe08d445c4285850a0a441bc46198036218c1bf83950b6a08d44ad460380ae256a2dac0250b6a006c23f82b3016517ce431837f075a0ebc02c85648bdf191c3158fee8b6b05dc431450599ae254c4b8893e89970094261c47f016108d600d837f046a2564145827d110a11fc9888b65091e112a256c37f075d11fe431847b86fe0e5211ac01b10c60dfc11a839580ae0eba11ac6490cde099411a436da38e006a1b2c3d7079e1b4c261435d920a240425488ce86932624125890e867b144c284432d8c4625f493e8690857b0af499e42f7858e245a0fcc1f913d10aa6196873102290a9e15388e5094e2382153c4ad095e26ca150c3d7079e1324261429f8ad622d42b1429d91ea2422132c38307022612114c38127a107e62c6892683e7185c1538dbf0c81031e31992ae803708a44b980c713260f641e78715022a099439789a10e620d0400d824b0486092447e893112360c94154831b034e16ec4ab894303e619b41a4829d11b607e41ca401b818e264c11489730e2a0454132872f0e6218ac4d0834128660e0c0138381003600940798bd10d3a184c33286750d36255c49e894310da0b9445780a912b5099611480c7132625cc38a811528660f641e38383004e0e0400d802504ca267c399829f05420bdc2bf85a10aba18b447e90230c260a8c4ab866505ce21dc3d287ed0d2211ec1b68623131e11fc4a180af115d0bde1508229018e264c4b98715022a0994399899f07060e0417b855d0c5a146447e90230a76153c1518957133221dc0de93190f4d0bde15082650452031c4c989730e2a0454399899f0706009c1c0837f132e162430f82f711fa0a8c1ae89991f6e24c419e869512ae408c31881b286bb265c47e854909de06f43ba42f784ca267c2c482a1053e08a4063899312e61c5408a873328660c944cc853d07060e041bf8e9f1d6e3a4c32a86131dee1b4c75842a184ca0a7c11480c7132625cc38a81150e6650cc1c183810496090c47e893106ba424436886130c5e454c4c7429f8452031c4c989730e2a0454399899f078e0f64079824b11fa15744cb85a10b1233ba132c29f045225cc06389930e2a045438b899d28660e0c1c092af17a21a7431b8603128609948e7881d206e0b84549880c853f031c4c9822912e61c5408a8717133a096412d80f31286255c12582e111fa09d44b64229818e264c43180270036009414f822906a61c6c08a82a104b609f4079895706f217b40b4817529aa318446d80ed115d0aa61c1837f0b5a16bc7da899885431c6c95781150c561c3c4ce429f933e0a7c114871f018e264c431817b2071099681789568453031c4c984c91322218c226817b111107d6264911c818f07d4114899d04ca0aa415382ad054225cc4448943015a00544c780c7088e2642154c86313a226744d086f7022a09d41c1838106c21cb44d38813102a20743fa878b206e0aa416f834912ae096c33a82f7128618dc309829110110bde1a489570cea0b7c4d083d9004e006c1e7802505ee0bd4457891b09260c6c30c85c11262265c45a85b513310d2617082e31286069c48d42a986821bdc1b282491236069c999894284eb0e0c1bf853b0a8241844cc426583ea08a44ce89eb0e4225cc43183d907060f3c1bf82a900aa099483090091332070c2a085bf1262090c2d88eb884cb07d4114899d13d61c644cf872112e6185c15386ed0a76190440a878b04ca207481b834912360bf41248274869306b491a894284cb267430b82a70a76190440d880704c90aa6114899d03ea27ac3908973054e1c644cf86170dda0aa44c783490a76190440d8807099609964cb858904c9132e114899d13d61c644cf86170e4225cc15386ed0a76190440e903707060e0431c902312ae21dc124891b035a224a1a4c99f0c2e0f641e3838306fe41844cc85410c82206c3f88349132e402c0d485a686930dfc1c19061133216247d842a9911211544ce426587060dfc29d85631f6e22d449885ad048617ba114c22913421c7414f89a3133d08a60fa82bf0452267c3918782845307d419289990b5e1a0c14f86f10aba1ca44cb89730b12187c1a0923710621f847d841f591fa09944ce82a9133e0a7c37687290e3a25cc4d082a304960d040fa894f133216bc2a181bd185e48da0fac265133a0aa44cf829f0e5225cc38e89a10682199c47e824b05461bb41a486970f4607d41148395126216bc43d8998869323f4154899f04ca267414f872912e61c744d086670682132c4a1853b04961bb4267886307b2009c00d83cf004a0dfc17e82ff1242246c45781ad00ee265c2b3858910f6170449885b306923844a058f5e89970a8c31182f90ec61a5a154c265133a009496687230552)) (q (ReplayFast.packedGroup 6 0x4f4397831d06da08d432a83c707b2077c2d088c707020dfc6778fef0da610ec446838300fa11ec112836d046a19541c0813d0e5e408c18e83c707b2077c2d088c707ae00841e784291a5647d413c8476827b0db403e847b044a08d432a8381027a13ac214413d8eea01f423d8225046a1c7409e836d07b2077c1e781431112227444f8895111615543338621083a16ec1a48898828701f423d8225046a1c74267813d02860c741b6853b078e0f640ef85a10dda0f3c1bf8149135e20344ba89b10cce0d0400d85550b7626ac2d78b9723e63d7a0a4c449029104f60a1837f119e091425c8901027a23fc00d847f0892220a09ec07d08f6089411a82450e3a244448781df1212187c47d831d0eea04f444188a3054a0bfc483424580fa243c0ef89090c3e050c467847b11f60c741b68225046a19541e383d90b421bb41eb83830702006c397855520461fc448588f91202191427782530cd60b9c23b88e7105217e420588ff20fe10a20a1c31d06da01f423d8225046a19541e383d903be168446383d707060e0401083cf06fe04fc0a182770e5e408c19d843b0546091448788f906ba23fc1738d0b085247d423b42a3869609dc23d897b0eea1134443424586960cec13b8143063a0db403e847b044a08d432a83c707b2077c2d083d707020a8c122880d0b6a1d6c21484a9093a04e470242a385460d2c05f833b070601f423d822506da08d432a838104ee1cbc811801b0aaa0c7446386ed01e63fbc332836704a612bc173833f10ee187c99a433f867e077c03e847b044a1bb41b489d2895f0cfc03e847b044a1bb41b489e286cf0cfc05f83c707b2077c03e85a108f60894376896112ce12a4684836886970db403e847b044a08d41c0837f067610ec1c1865504ee1cbc81181df12ee26ec48089b512ba092c19f82a30d290cee23d807d044a09dc397813f06da08d432a88c707ae0e041e7837f098a0a2e36989cb05163fba13bc143063a0db403e847b044a08d432a853b078e0f640ef85a1118e1bb41c0837f0e3a006c2aa84ad19de01247f7833b0cca0d2c13b843b094613943658429106623fc406897513561ddc1518cfe84ef01f423d8225046a1c741b6836700361554256804906760d2c29d86ed12ee240413b89b686cf01f423d8225046a1c741eb83cf027e10ac26684cf063a0db41e383d903be16841bf801b095a155402485bb067612bc7ab8f9b1ee216cc914946486770db429d807d08f60894376898d1222279419f8277849606f492441438676050c0a4c07d08f6089411a871d099e0c741e383d903be16841c0837f083e052421d84e51e9e3da48e094648293108c20e841f063a08d41b6853b03be01f423d82250dda26ec4da89bd0c86199c00d868f0aaa20a44db85af04ed050e19d841b027e0c741b6807d08f6089411a8655078e0f640ef85a1118e1bb41eb8383070200941bf801b0e5e125c2aa90230212107c6818d011cb63fbc369843b1f0a25dc48089b7028605242f7433b883e102c20d813f063a0db403e847b044a08d432a83c707b2077c2d088c7079e0cec38e801b0aaa11fc2dd8cef1fde199422484231106226444f8895069316bc1b3880a867710ac18e807d078e0f640ef85a107ae0f3c1bf8497098a3d3c2178f84863b1dd403e838106fe0db423d8225046a0c744e58655118e0a2c7f7843b0da613a4397431d863a0cec0ef847b0b1225fa19dc31d0f4a01f423d822506da08d432a81df07060e041a48341067616244ef902312c91e960ef807d05390d260ef831d0f32092c1b6807d08f6089411a86550a76231c0ef86ed07b20e041e7837f01e63fbc3328589136a1134224801b138226a41c285550e3a10a43d889d30b76277c27287d1172e1fbc204431d80fa11ec112836d046a195429d86ed1312243c1a487a5205a0e0c1c0834106760c744f847a580fa243c11a836d037a278c2aa801a846b077c03e847b044a006c399872d08fe125446182350b120db40ef85650a361e943d3801b00fa11ec11287330e5a125423f9071225212823d3c36d0f4a077c2b2851b003601f423d82250e661cb424a847f099e0f1c1ec85a1004e0004017881b0f4e37cc09b81b11d3e302c23b47a787da51948fe82628f4b006c03e847b044a1ccc396849508fe133c1e383d903be16841bf8f4507e6496c3e787cd028a3f2440d9071070e000404482431d2508d603e847b044a1cb400d8733092a11fc3d241df87061fb431c8381046a408c1b6853b00fa11ec112837f003611fc1d7855f0ab615440248733092a204c40d81df0f4e243240dc47b18a9077e12581de902701f43d2423586da01f423d8225046a1cb2406c24b12e91fb63f681ad0fda09bc1c1807d08f608941b6801b0ab61cb41c087ed0c76408c40683d9078e169c46388cb0da60dfc36887ef0e66125423f84cf09fa0ac423b840903f21f3c0a2906b0709203623d807d19ce254c4b782fd122d1fb6012801b0d8311fc05a427988f601f413c44c3a4ea3ab43e6447b80fa1b0400d847b004a1fb426183c707b201f423d880d0c72168436087ed004e06d4191c86306464ada406c07d08f61b0443183d7078e0e0421481750939201e2ad81b28fe30e041bf84c108751fb61eb83c70fc302bc24e863c8f4f497c48047a5937627a4227889c8f4724bc4d447998b12) (q (ReplayFast.packedGroup 6 0x23c431411f803619b479940c78036146c0f9811f046a0a7c79982a5018e08a449489270c2e08d414f801b03e6047c28d80111e3a17cc00d8f33199e0964008807b0dda157c28a88f31e7206f438285d91cdd08d61148921023d08a608f82590a36006c03d8229046a2f4466485130546300a114c11f04b218dc95781f3018e146c00d83d9079e0a7c2dd8f331e7208a4152c1ad0547069c2b242298b5e24aa08fc1f3018e006c03d886307060e0413c82a3054a333466782290d3a01dc08f84771c7e406c17b42a585460a9413c801b00f6218c35581f917a205d4a1942a58022009415986c08547218c13c82a300ee08a4008801b00f60f641e380250b424ad41528057016a211c0ba8732854b0dfc1d98010845309e408581f3018e146c008801b10c600946668ccf053e376479982a50aca0aa46b78057016a18e442382291fde01f422542a98a3607cc00d829f1e66031c13c810b054a15946658ccf199a1914008807b23fe14541168f38854b0dfc00d8f110022218c0ea80591ade00d4015883b23fd0a8e063801b00f61bb44938915053e473c40a878b0c390a7e06388ad1f4e06a446a4235915a08d40d48fa684f3132c008422586fe0eb400841f383e60044431837f044a157c93d4277895a0042112cfa703e6004400d807b07b20f3c0b28c6b229e145411241f38a3607ca129c637255e0aa2122c011252a218a112c01b1e3617947414201805628b20a1c01b00f60e0431a8143085107e65b2861883e717cc00840c78406031c60181f3114e07d61018027036a006c742820504de11da0f9c0c70406300c00d807b07060e040f98ccd199e1a74100847683e70824101802726c206d40fa820d0095076e00d807b07060e046648cc71e661a7476582131d05031e10183d9078e031c2d380c703e60754101801b00f60e0434c8fa728be144c66492d6818f07cc0ea8203004e031c97181da83eb080c00d807b078e0e0c1c0869d0656333c03f820f1865031e0fa820303e60754a2f851b003601ec1ec838307020f3c0fc80c70b7627b42d78cd50d3a3b3a0fcc1d5004e07e4971847683eb080c0f9801b05be076c12381f503f23a120fac20305be076c0f981d528be146c00d83d9079e031c2dd89ed0b5e083479c41db840607cc0ea933d28be08940de801b00f61bb415581db0ee61dec3fa881d0c8217d430d86170a3e07d406382450b5e26c2122c0ad056622e20fac203003626bc31e91170651076e12381da83e7080c008801b04a607cc663855f28bd07ce008886303e6157c94a41f383ea094c4868277121e163412284770036333c101807b0dda0f1c99e88cb0cca07cc47d831f00fe0e2a122c01b04ee243c2c68ccf04060af4008807b07060e0418182f111ee23e431d90230a2a091448842778406146c008801b00f60f641c18381079e180c2af945f018e16ec48885af19aa3ce434e820d1d9d07d612982030022006c03d83d9078e169c0fa855f198e33245e841f587b20f1c10185a728be146c00d807b07b20f3c0638bd10b7607d44884275803601ec3568ca3194a2f42129c203044a08d629d801b00f60f641e3838307020f3c7d385a70c661ab40d58235229e23c45e8871b204614146514235803601ec4a0853b0022218c28e8bd104fa0452112c53b0406004443182bd00b20eda0a4c16f09390046008898f044a00444c79153003601ec37683d9079e1ca438e872312e626844cf8341046a405c47e824b04a626642dd85af0a8648dc41a81490631094e2a7894e846b006c03d8723133e1c744d086670e5225cc1a083d9078e0f3c2d089970b1208d47998253064a23f4125887b126217042d98f3884a7268400d83d9079e26642dd82458b5e3ce211ac53b0a7a253c4cc422591d626720a1c69b1fdd01f600d807b07020f3c1bf843b1396033c369898280431e6444e4011802218e4317807c802300841128165003601ec1ec838106fe3fbc11a86d308762644008916d02863c442178f2e802300841c18381046a408c4ab801b00f608940b28fef0d36267c37683d7078e004438f855d0e3a25cc47e8d2b0496250c31194b6846b08940b28fef046a253c29d82450a9e0042122c021003601ec34d899f0cca089423a86ed132e050c30f868f10521e84283423580422684112801b00f60f641e789990b7616bc11a916d02863ce211ac5af003601ec010822502ca3fbc34d80110aba23f42a18f350292144c79c4149803631aa008c225004205947f781490021089600d83d9079e192c324914f133226840fac5af19a900464ce8475003601ec37686650d36267c30b868f1052411400888fd04ea19048e782ad128602b44444149804205940a4848f12b207d44c94149933a0e0c2bf900b0a7618e4010801b00f61bb44cf81490b1a211c48d88b1035a250c0efc30512d9059600d813c8293006c03d83d7078e0e0c1c0899f0e5634ac811889280fb008400d807d029219b46648142829301f401085630c96050e00d807b132e16244cf86350d363fbc09eccbb17f603ca03ec021003601ec1ec916d07020dfc788899d132e151c799829f077a10ec9e68f2e8043006c03d86ed07b20f1c1c08165045210a431e85a10c5e267c4ce89971286151c4b6830505f20c0c45889730646246a00dc02110c61bc402c801a80431dd423d807d044a) (ReplayFast.packedGroup 6 0xdc08f8aa9060a2b4418d81cb84822ada0decabd111e19d40e58acf0c561aec35e81d315a61bfc04081bd03a22aca0dec88f0cea18ac35d86bd03a62b4c37f831b0379074e00886e529a21b9a0e8c2fb05ea2aa416c8ab8839745e455e8711037b2adc121803682cb0204496804a82930b1455482df05ca0bcc17782eb157a2b44559866f15a6069c556869b055e1ffc7718ab704822b3c37b803682870bbc554811f82ea27d2063c557028101f600881cb03a200a203dc54f2061009e5b0903116c500961be845b21a9008601f81d280370be41964011818e050c010861500220094013857f0a32006c03d86ed07b20f5c1e38381079e047c91c829d085205244ed89f100fa13fc15a8d2b17e61ca42dd89e318d226240de834120590526010861500220094013857f0a32047c3f581430c8e006c1ec83d7079e187c311868b13be251c12c82b51fde2fcc34085bb13a60c4c2d78ece8287008430a8011004a009c2bf8519003601ec1eb83c707021c7438b811f085234ac03e861f0c46251a08fc021023e276c31289ae823f0084310811e80fb00844ed86271299009e00d807b004a01f438e8027018e008430a864700220f641e3814319863cbc7f785a10da2156c7988f2d0ba63a020a1c0210c2a059203ec027018e008430a80250c8e004400d807b078e0e041bf807d10d60eb47f7855b0a123cbc27284291e4e10844d7811f8c3e26a203ec027018e008430a80250022006c03d83d9078e1cbc15082bb1e5e1a5c3304027804218540128647003621ac7f784a3002201ec1e3837f004e10bc1d68f110ab61422013c021004a00441c0837f018e10ec1d689bb0ab6187c4da4021804a004400d807b07b20f1c1c083cf06fe031c013871d075a156c2aa85a10b760084251843b00fa3c4479c842f136e16bc4de407d8042006c03d8025004e0f6438e83cf00220dfc1d685550b7601f421794a71e25008600d807b004a009c1ec871d079e00441bf83ad0aaa16ec32a83810286008421484e51e62172c78c4021823e0094008837f075a156c063847f0286008422487a28287006c03d8025004e0f6438e83cf00220dfc1d685550b760f1c063855b0b42133c7888f391e3a0fdc3bc92290811047e00d807b004a009c1ec801106fe0eb41e380c70ab6168403e84e91e5d01f600d807b004e0dfc1c0807d09d210ea03ec02500220dfc1d6855b018e050a013c1db018e0094008801b00f60f641e382250ab619542d081f302ca009c0a48f2f0286031c03e844d088a0084056892f023d05261e383d9004a004411280c70ab6168400d886307ae0dfc0fa842f1e2201f422684d10042052478541f5803601ec01282250caa191c008855b03e607d47f786650aaa14ec06386ed137626cc4da89b709a21624277868f0a061e8441441f583b64e4a0b2c1f3004a191c00d807b06ca05947f741f3804a191c00d807b07020dfc21d828b0991076e012801110c60dfc02c85610765009e0128011004e201a0a1c9bb0b1226d208fc9c1088a26a2063c0250022006c03d87250c56031c2d59393004a004400d807b0e461c5c264864710c60dfc0a183951119031e012862b0c9e191c008801b00f6146434c82750b360994282407d939a16244e0402580220f641e3837f004a047c03e85a10aa20eb203ec11f00fa006c03d8733018e004423f889913c201f408f801b00f61cb424a844f136d047e03e8025018e09d408f898103b6096412d894905c2259a0edc0c7023e076c4e28025003601ec35283d7079e2f44957864d11be27944db84a71989076e063811f13c2009400d807b0afe0acc43589ab17a2193422389b6823f009400d807b0afe192c4358bd080fb009400d807b00fa1c9c355811f0c96076a08fc01b00f601f438d80c713ca00943558727023e076e0fc8bd0823f006c43183d7079e193446f8cc502d20a9a03ec025124218c413c4025818e0044012807d023e157c44d892313a6162c0fa411f80fa009406380110036218c08f855128be242c491824703b616344f181f302f61a44639814283e7009408f945f018e01f400885511246076c2c689e3004e06bc4f0825308fe0acc44c84551355076e008801b00f60dfc6678f110a2a3ce497484a0823f009401381b080fb009400d807b07060dfc12282bd0536047c03e8cc9267a1fac298894f0da2099203ec0c7004a248c336811f03b6229a03bc3750e650096008837f075e0094101801b10c601f40858077045208d4085801110c6015c00d837f00e61d243a587b90f9e172c0f98f1324b6006c03d886306fe135c26e8f0d1e1605d49cb41f3818e0fb40f942298022218c02b80c700360dfc7888dd907da01cc3a4874b0f721f3c0f9c38f21d6102203ec01110c6015c03e8c90804b01f40088863004a09dc02b80b106fe006c063820303e6374c784810b04c601ca0f9c1f304ed01f6008801b00f6218c1bf807d197e0ebc11484eb02ee411a131cc170e91094e12c801b00f6094c399407d80fa06b400885f30c96031c11484cf04c60fb4929426380360dfc2f28e7a846b17946d7422984b20f5c1e3861902861f8203ec203018e004400d886306fe3c4478e83ed075e015c0f98dd900fa0e3c131842b0002487c225407d80360dfc78883ed199e09643de87d10812133c26e827308963c9c03e8fee83e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a82282c27709920f9409b9117040617642f282231b2a20f423b8d3d001a363427384a68993542413b44798d563b1c285444595be3b046a6427784ee11e422285eb1cfd09de23c844504ee3c9223cc4790bba53d423c85d10bd63af4264925b24ea179c28244c987da0df43e787cd1f921ee47e884a10442146c77b8eb12466521c2648e2488f353d422282771d0624dca7a82771dee533c92d84cf09c2179423c8fa28a330fb427093548897038c9f090c2888b111413b838d0256038c0478079075a3bd2222d4f5089611142f585dd1d51111613b844b29ea11147c544f1a7da4782225c44b29ea0fb42e884f123f217ac2ee85e728ca49d475e85059d6200dc267850489e317ac2ee8d5085ef140417b444ba9ea09dc1f6932f089511e62828f968897353c2f28d908517101414542798bda3cea13bc27722860f9c1e583c504f2112c23c442d885a13c2225c7670f9a433c75485ed1dee112c7c94277a9ea09da15dd03b017109de28c827904ee4eec15d42778a3200ec13c8d891d522a44a6792d328ca265413b451988f21f0c28e851885770aec6a8451d84f23a1413c8479104a3f243e6927524b63cbc26784e10a0a3cea28cd4f51e4e09e613c914307960f1404780e3025620dc23c83ed0ece1f3420485e50bc2133c8a7908d006e06341a9837703d644c227fc3c9078a1b840aa84cc84f309e42f2851907da0df427f4519a7760fb41be85710a3212fc74045198ae248cc70c91fb16d9145697394408a13137420f93ae84f311e41c685e51cfe352c2bf85e1006e09e4a3284cf1dee3a94282c12b0d721b5c1e583db0afa401c97c86a902d2410a27fd0cf1dee15c43e78d4d23f648cc69844bfa56649d2257d13910cd12b620284be88f312bc23c84ad22860f9c7c882bb1d7912b623c84af09fe53d46ca44798a0a04ac04784ad0466473411587571f9227ec65487cd08f25192283c5d91d09141625784ff0a0912b6257850722860f9c2564507895e13fca7a8d888a0b53d49f544af89fe172c25783ed06fa17946a991430792023c071812b25ca45040258017007e0f0c86d86c31c4d140e2678cb289ff13fc2e583ed095e17949978e8689ff53d428184fe81e3044407845038bb20fb4754932f1d0913fea7a83ed1e724cbc7c844ef84722eba265c21b23a904863248097284e40bc8119347081e0482264c56d23f512fe235857d065112e64128dbc896b086c95f44af8bca3aaa256c5d91d5112a672085d91c31129e202846111be0f9403383490afa04e463a8e88894717946a9449581360a62243c5e526e511fe2ec8dba88f708bc2de444b8d723e12222c5e51d4d10ee2038328884311648eb440b812e47241a043f7880a49e446f43e1880a0d2c1cd43d9a5e61cfa1ebc4051d010f3e2ec8dae878f3ca42ec8e7e8767148c2bb42798fa21d0c01a802d231a09e21cdc405229e3f9c1944395844643921c9c68d07350e3e09f8221072500460088fe88137004404d43838022164a1c0c01117f90dfe00888ee819b004406640c180220302068c01101a10496008812486db00444ec43698022326a1b3c01109690d9600894d086bb00448d5434b802219c21a4c0112455072600881c8868300448d9433f8022478a19dc0111fbd0cae0088fb8865300441f0432580223ea2014c01100510c8e107943c863f1adc18ec3ed063a080c3ad883924da106c26794ae863b52543e79465099e4c8218cc21b25850c5e04e92d6862709bc8594301841645a48e642ff8e961dfc51242f1841600bc1f682f10f510bde20f838485e317542678225006d0bae931838485bf088c00642d9858a46d207ed42510490036163845f028e46943ab87650efe003407e42d599521d5a15ec5e508ed0aee4128fc90f9a433a159c0090f990ab62ba86b881f708141638223104a1d5c3b2877f01f6003600681fa855719fc16d42a988b6134c243400f801e0f0a153c41f09ba4982152c41725ad0a8e8c58c7881e315cc22e82c701e21f2a150c64b28910a7e1d78860853b106c6ad92d2853711740a5428b8dae385a13cc02d00921f3c3e681450f720e2485b8ed084ef114c39f928884eb118490d4265989600da0ebc1d7149d098e0898fd684af180423942558d3245ba0ddc03307e61f343e88fc90e8602240438bf703764432129c0df0029091600882d48453045c4a2401384aa095c00941c7838e154c81842258d560f8c9908203283249b41ed8a4683f3051c1fe810f22c107d60fa8b3d04822d1a0fac24b04862cea0f9c413082a32ac29941db8c72428a0e9cf3f09a23d020e8d125062e505a0e5c6f50df62a7a0dec4391dd505264a2912708e22b5a0a1c3050602293208fc143023e05920a1cab30292050c025823d048e074a0a1cab30292050c1888aba8287050c0a4cabd037a09244898aba823f0b7c08f8abd037a2aec17282e115522ae40d38aad049600dc37f871115a62b3c097896a823f072c08f82df0d7e18dc13386bb157604bc0a4411f8622047a0e5c01105be223c0e885970b3e4cc456781cb006e1bdc569871306a648b4337840529a20f8487084bf158d072e16f81cb023f047c17541d3955a537c55b41cb834e0abc55687ff03950746008834d06f20aec5678c8d1572074438186f715a22b4c6d685970b3e1c4c7ef86e683a30d347ec8aad0102) (ReplayFast.packedGroup 6 0x2f9c13780e31f590016189855d000a3ce47428ef71e5e10ac13c40058aba0c4c218883d07c6144c0028e8718e615d487985a10d3e1ac40df8612800b00ec28981eb017e0fb41ca8d55040e45ac40f87570e961dfc038800503f6132c1628ecf0246043472043958a260f8c0f5857521e6483c2d0869f0d6242f4309851307c64544101862302160e5492d84cf084a12621cac395017d157618980bf0c3e50f42b68ebd0c3637221ebc0e30ab90c4e31083131e4e3a1405f8ef71e5e45ac08792331c7d0c4e310843106263a1c2ba8e7f0a2607ac05f84cb0096044c10580730e921d2c3b385f307ad0c4e21886210a2607ac05f83131e523bdc8b584cb0c4d0c4e2188621062617b42f7cf2b055a17ba189c0bf1dee0c4c8b586278226043c6ae89dc8c4745ac05f46218c3e16d62b685b48c3f10c40f585130ada02fca1e820b0996012a30cc1eb099511f628984ca88631864218861908fa187c74180bf0c4203e4097916b1c7a119c8c485ed1e6d188696a8ef71e59187e30c847d107a17ac7438c73025e038ca5085e7006e14cca5191888c3b3bdc740461988fa02fc30c861d230a3ada30ec47d0c3202fc41185eb1d7a186c23b810d1c4a48cc77b8eb08c3702fc411810b071a038c1378fab0162106c77b80cb20a23ac413a80368c3302fc18f831d0d5650f498585ed1295180e05f831d0d5615b471045198bd6388223ec47d086211f405f86031e4a3a0c28c8f3718ca3b2c30bc11322d5180e05f85eb1d0e39fc2f38037055a3194740804b0be6044c105916688fb02fc23e85b517e217ac20d8f8b1702341c73045b5817e208c7548b810226180c712447d817e208c23e85b50ada3aac5c081130c06389a23ec0bf104611f47538b810c2b044c7118603809617d6071936a88fb02fca1e820310462fc410885ed047a3f443ab8fc9028a1f343f1946509fa11f42d18eed0d5a3e3a2dac56d0bea02fc01785e71ce200dc94382ad0406082c75285b5009517d671080bf1046044c632804a8adb461405f453d8bd63cd2218ce850bd63cca1e9ce1926d6012a1e7c6b718b90d1e537934705a24e1219bc6b70276086c137833706720d3416e429b843651e211ac3d1224d02fe07c8235017e0f3c1f68ef71b6e101423084e708564414a3a8036846b179405f83cf01f208d477b8e0508564e2211ac83d017e0f3c07c83ed0aea0f8c77b88270f9a17ac9688235185243cc8b685a118ae382434f86b1216a334211ac0f90bd630a42998ed6837f02640a5c425025e27ba05fc0f9017e3f0477b80bf079e16b41f6837d219e1f3c3e687d9028a3f243dc8fd123b24a942508347086206fc11a841f05660e148fd8501029502fe07c83cf07da3bdc05f8db51bfa37e41568e01299e4b4205fc0bf0a7614f205fd0cf0f9a1ee49528fc923b202fc7e88347094206fc3e781450fb2137477b83cf0b5a0f4c20f83850ca64e8c3fd861f0ee20a6c24143d381f236bc1e98dd88a7b433c3e687b909423f243e781450ada107c1c280f9104a14f46dc456d81f220946d745318bd6375a252c4d3288d0f4e07c8ef70a610f3e1e780f907a6121c708447f88ba4f6a1e9c3cf01f2172c23f43cf81f20f3c25283d31bfd12e60dd92d087a703e41e98dbd18a615fc41e85ed0ad912961e780f907da530c25c43d381f2383407c85f4879f180c30a851301f20fb41be83cf0bb247342b9822b0eae1d647e487c50efe1ef43e692a524b6175425280371b6e52b41e98203214d0f3e07c83ce8c2b176407c83ed25ea36d2301c5d901f217446dc45f980fa31fa2fac5eb1b7910ae3d58275027e10aca7491d88be70fb43ab87bb0f9e3afa2f7cef71e4516d695f8ec109fa1f8a07bc0f723b116ce20d90828b5f101480845ab8dee2a2223cc12f08f10f4e230912f22da106c1e98a8f070d164e8a690248b1b15c48f240bd88ba1f4a009c02b00760df43a4874b0f72004c9648645017916262718d988aef00bc9dc456d9c2a157e097850a8abb09d43d5812f2942054c4e5455b890e36ea2a9c12f231115466aa80888a9f1a64396414b8296194c3fc876e8a6715d48b645319baa0ab42f68ddc8a4715d4602451fa26e30121c7c03b1f921ee4044838f23b1147601d8509a19e13263e787d10e961d0c474824711b108d607c82348767008c1d943c19dee35aa1c8d26909ce054492580cb1abd0ace1e08508853b1b842e0424f895a093a13bc09d270d0746159927481f309dc07c8139a542025c23381391ffa0f940b1816b016212740e88ee481f303e4264829d0a3a3bdc1c8451d81e609dc27384a718d50e4614e80f91d010a7677b84c90a3a09dc2ee83e5027200b407c83ed06fa0a746448c850ae206ec1c887c528ca051422c84cf10064b4a264c51d01f213247128e8504ee03e4264829d1db63ac214ec02d053a3732282c505006d147607c8277219203cc69880f90992354401d827706fa172c2b885e11aa6479401b8d4d0a0b139425340f98bca09dc28e8505099243246b78035254204fc9198f2f23b203e448f451d8bca09dc28284c9222e080c1f28067026e11dc41287570efe088c71f82c7001a215c8428f2f1e7215b41a445058a0a075e2f285eb005a2a4441292d307121d6431287430f7a075c5fb45058a0a432413b450584ee3ff409c83e5026e141423380971dbe)) (q (ReplayFast.packedGroup 6 0x46141ec8f1a8953119c1f1857521e6144c2d084a90536141e358869f28b23b92189c3130a0e001478c83ed1c71141e8c2803487db00ec1f6433b87a2281c2e04313806a004c22283e3000a15d420292d50676139c1588211062638e4086916a8627118494391050e9100d60028e7d000a004c01d80351d36438c3dd87c1028a1d7c87b91730836341c70e4035800a004c22283e30aea101496a833b08c2139c1588e1d220a04347664013800a141c6a48035071a15d40098e9d04ca11d41f18e7d0762341428e8203189600dc328858b06923a6c85287c1195a0c4a2c5d23113350c4e3dd87c1028a1d1c18987e28a3b0014943875b0e92106c3dc8cd1214a3a6a009c0050a0e39f428e83e3000a141c6a4853b0a26454410183f900264a1a28ec507000a39f46a48431000a4d2c84991210406042c089851c8aef043c72b4507800a141c8c28d668adb09fc9164507a30a141a2aec6b70561141e283843107c601ac002838d0aea0ebc2ae8f1b21421cfc3dc90a51e320d242b4c09110c1157665f857f10d604bc1f185750a2643cc05f850b0b420ac40488f210d621a7c1b1861314e2088ca5082b90ffe294a283d2730a0d14fe10882b08a3b1edc89182b08a0f00148c78d668a07144c251c21b0682008c18a4445886215d400284a31cfa448436487ad021e111470e44bf9d3612b69198e1c8947099425184308953192c32381eb1831128e002916b0226144c30c82b089230554408443184ca001421887c31bd910c60028e99000a10c21cdc4ad07350fb6a12917284cb001413283ed1d3111167e4876723b20f44840426587da001474e8e7d0922352401694f504ca14fc08581130562086c2224491800a0fb473e8ce504ca1244a4c82b0892300bc002821b025a038c9d4936b0f6e38743a9924e888b52c43a387b727510fb6a7a800507da3c5c8c2826487db00141f68f1b230a53d413243eda9ea09948c2800507da185c15843ed800a45ac103810f07da17d471c4431a30a3c5a215cb5720a90fb600291752846359a1ecc5e91e410f4e818831e878f026404b847287833284194438f8cde1c6435e43239092092c42e424580d20912156c719245909960028df11b66001401d83f9103e1d643de90e31bde0ab4132431fa9f616fa12bc34b04ae1af218ec54d153909962f48df684032b8c2a38ae683f728d42a38a3683e3081474c41d784fa0a240f7945e82030a348188cf4817f086c8a84007980e043c50e4005800a02fca838100800b02fc0809431000a02fc08081d711d2001c7428247047a1e4c3aa8fd083af541c05f4007800e02fc080802b220e23a408582030922460c00383e3000a075c74180370a2617548a88e8683af001400385d10bd6179c1328e86800b02fc411810b020200ac00280f907da02440eb87cf0a0651920ebc0bf0e96075c9438dc9017e04040a2874b250e080c411810b00564ea20ebc101017e05143f184fd0e964a1c101800707c6488c77484cf1dba5192080c00503ae351405f83ed03e2040400281d71826304400380bf04463f443ab874b00e6042c2f585ed1ada142c6b941f183fa35ba0ebc00503ae07c40fd85d90b9635420fdc4a31b2907c605f81d7000a50f42b68d510b1611143f141d7800e02fc18e86ab063e00140eb943d261617b42ea8d5283af001c05f831d0d560f8c18f800503ae50f4101930b0bda33646a741d78c06001a080c207017d001e05f81f1000e04040eb920b1e4d075e0f88007020239fc2f685ef078d04060eb80bf03f632047548c7d020107ee05f8823021600ec0fd82010ada3aaca28945d07b2080c0a287931dc207548c94201817e07ec411810b007615d4a28820322b208043b381d50e7e1eb4a4e400783e2001c9dd80bf0a3a043c70c92330c3907c600281f11ad202fc00291851a9507c600281f11a8a02fc00281f122d6043c69a923307810c4e27e949c83f700d405f84fd0a261f8c3d687b70f721d4c3a38b2111d215a446c40079cea02fa002c32303d60c4c00280bf01c607ec0858217287a0e3c73f8ef71d0248cc2738e190f1e001c74385af0e910e3e089810f07a5085e1018217288a012a0fdc0bf10460c4c0fd8e7f000a15fc07c838b1dee1e3c0398e811d0e47743a441fb862602fc41180e3000a03e41f6837d03f615fc9b5838b1c3215c483c807286470c4c1c783231d0507ee025821703f50e562ee8e828647001419180be871f1774002434184de04b405843138bca0012078c3db071d00160788005017e0c4c085842b1d0a00bca2e943d028a080c9d48dc8862703c400283130a0d0c06086847685e303c400285070b6a03c6215839503d6144c265804b01e20f8c00285ad017e0e341788301021604341a08e18860310ac1ca81eb0a26132c02580bf060200121cac42b072a012c078800507220bc617880be872b10ac0788005017e0c7c1c8c5d11d050d06233809707224724203834081e300141ca851303d6132c05f80f10862176473f84998226012a218c51303d6132c05f85d90096082ca1e40f18a2607ac26585ad017e0c4c2ec8e7f009615cc10584bf01e23a0491984a8872b0e5405f842b08623a9c087861488631744002442b8bb200121cac0050ba20c4c2ec8e828627208c05f41f18aee02fa09dc13b03e109e62f58f8a83f73b2403941bf825a) (q (ReplayFast.packedGroup 6 0x1e9fc80c904b2100c2ba914f01be1f14139810301222d5c67a8007073a0e7c0ef8183015a2da453d8a7d088e2a120efc28f0aea453c56a87d4800f15d4048826d04e6077c0038011079a16841308bed10c1001e048826d04e615d42d1826101aa321c5f68b6903122d842678e3d188600bc72c800724060ac2130c18503061c9c1c7866a83bf09844218a0913ee00442a485a313f21a0c123804b1a9e388c6dc8e83005a0c2a06fc0c904da09cc12c84030aea453c9fc80df012a026414c86131626320c36e86f281bf032412c84030aea453c13681df01be038c8d3910304ca405498f82730166106c7f9935b1626164c86e822f027e054c0b4816b23ce1b1436786ed0e661a0c1a180110e26261c1b584b38b6a135c94784b30f9e117c0a28e3b21ee3682389c2010e261c946f88e9d1f9a3c6a392c4d70fc90d0e187844f130e0d0c26b836b85760ac21a1c93312f2240c4e3895f04820d0c1b540df84da09648d38273033a4e1c0d380df271616941e68095019a1dda389caf10e4a2b84123804a83bf03241368259080615d48a781df012a18d614c83b70749077e064825904da02442018575229e1dbc0da91a70166106c3ba86350052077c421463584b209b42018575229e1dbc00f819503421c4c11785a323ce3efc427818c83bf06c4122802904060c3c43885471c7a1d6c62141b591221d8c0f740c9880615d40ef80c904fe1f143e9840316ae1e92064c4030aea453c06487e31122077c15893f90afe41243b7947f0f2e02c405c82bb002e008c04c8775202a06d43d187930b3e18d41a586128fc7100c2ba914f272606cc3b78fac81931f8c0f081e726ba538c02080c88fc74e4c0d98023032a02c486d8fc68f4b06dc8d481b304064eac1db841b0eea2d846f8875b1e35077e20185750f4a09fc3e281df0fa7038c058802303661f4c02c81830fc30dc43ff87d586a6479a3e9c0e301721e5ca3f8041080615d467a857f21ce48247f9875506d2194c2d086e107921704923834f0d96020439487928cd71ffc2e041df84fe0a3420181ef235206cc9d58091076e1dd45b090e70eaa280c5438a5d150a1c0c0ef432d93fa27fc5078a01163219ac19647cb88061f1437087188f8b0d7c1ad85c08f4b15fc41e84030aea453c3b780b10172005c011809503664e1c3d187a50122060a3d3c4030ece455c38247a5880602440c691b70e091e8e8a78fd906ee23343b1cfbd0ec51ca63d187291c011e8e089810d1cbd1e86399868b00951e6631a90288f272c645858b05161a2dfc58140c9812a3bec06f80c901a50aeea2682bb1bd91dbe5f6876e820745fc081478b8416374a3bdcff30ef3076c3824777a6b6034a3bad2090e091dce2cc904106961dc600f81ae8edf0e9407247678dae13a4398476582ea05dc7ed47558c6a4d6a394c1111b55080639482008ea72cb437b8b308e5315342a48b328e4b2c5457882e316351c6620185bb07321332227c8c1116e113c43e4713926a0a648d38efb07464bfc1db4705876e0e8a360c6c117221fdc5df82e917911bee9ad90e68d3b025c34e8e6b1fe602da365cbdd10d21fcc3818bde85fb1b2c17e8bc305ea2f62378ce6d1e450bf618182fd17751b2e5c28ba505f22e52364d0b925ba3f4a360c36117722e4235dd43b06b91ae698991a721cd1a7604b806904e609b48bf91c91dca469c1ae85a285d7107c175469780660ff45fb875501111a5610282de8d231acc2d4468f80660fcc3ea92748cff19fc16b45b58b6a49d2345c5ed010119c61d794d88ca740bc96d82d6898f055437084c68a5b194c5ae4199880614b427d8199063d19b68bf8caa8ccb28fc52082e11485194e5b986f516e919462f58e8e8c9f0edc430464b8e1e2d12322c5eb0095190e0158c4e89670fbc25984088c831c0c54a463d9f923bba31dc14709a6481231cc0a50d9918de95e924c8c6718cc73d43bf8562214c73e8f211e2e38e411183be8c673b0c71b82df1e1918c601b8e991fee3a6a313cf671ef63fdc7b7408ba4ae1d2439c8fc901160022135ce231d5e043c95e924e8237046c071901d28fe341c04b91a1029e053413585fb26b6188e58982988c43494430fc7cd0002445230ec1471669186e08880fa8c2f00dc2f58f5c8c2b40c42de4603850610f22f9c10f03a117bea088e4a890b088c153c2c7077d073e27484050aea301436b8c79039e538411740fb88ba107c26e82a701f612122dac7cf0fb212921dfc20502220efca08879c8b5f39f46d98e1d0b1700bc58b451d819a0a62283d0c7013a00a2254c37509d911163568c588073044401c443184364cda154cfed05510ece1e283d11dca1682189c575023a119c18983b31dc90f6614d8312871b0f8c09785a129424602189c3e3023a119c28385a084cb038c6838117203a053c80940fd800a0fb46f7401380261f0ca848264802703f4919801281f71f5c00194b48027001400980fd187630fc1c6831304ca144c07d821b09460c5409680bf01ba008c0ca8c0921ba221427f40fb800a004c07e8d9f062610c46d980fb05610c4e6cf8c3b187e0e342ba83e306923344097938125aa109c21288a9202a0ac434f82c712aa184c87983ac857704446cf40fd802600146f78005002603f46d94035a1c20aea009c013088a00d41898467269a04748c484a9000a) (ReplayFast.packedGroup 6 0x62c0209103000e453c143810b27f213b436c85c106aa0c3c565862b06161912187c43d013202d420d830f064a182a187c30f0a8e21c20efc23f0aea100c0dc80a101c609fc3f080412206001c08b8cf528560e6408581df0dc213fc0e785a5107e080c0b2858b0a5e152c7bd458b9d4e36e49a58e828a97398c79b80fb1f1d14be1b1838e83bf001c08580a1008215d420181b90f8a453c143823f01c609fc3f0818b22064fe427686d90b820d540ef841b016a4ae404c8203087a48f4263c30b05622774765940d1b9510f62a7916f0e5908fe05084030aea06e40208cf5000e038c0bb823f014602bc0568063263e50d211fc007014201042ba840303721f140bb828f047e016487384c7081a10f43aa86e1144e1682263c0a1008208fc02c90e7000e15d420181b90f8a05dc08b827f0fc2038c05a92b904061bcc37088110b8248fc15582210cc6131c28c858a898f131c2978725077d14be27184dd1f1d131e0bb8bcb0eca2d12139c68b056108fe00380a1008215d420181b902ee09fc3f080e319ea042c03181b725560e64101841b1fe62fcc26386530ec6191480288170a961e320dcc0a10082001c08584030aea453c9fc857f047e0964139826d014602bc05480ad014a0174031931f02ba05dc17c852f19062ddc33781b90c2646b40ef42f98082100c8a7831f0732164a0dcc5ad037224d4297830f0c4a4e8c44b8453138508fe050857505f208fc308c403229e01048818f8903c20c7c1cc92ff0d9d08fe17c84030aea453c05080e3000e05d411f885f0c221b3e9c394e31a3918469c981b32556065411782990a464c6a11fc00702ee05d42018575229e0284071804127f208fc0f08059045e439c8f386110de64e1c05a8d33086e3fcc13086ce847f001c0bb817505f2100c2ba914f0142045c80a80e30082042c9c98063036e06cc95582030046065420d81df0c8a08bc18f91e70732164c161896b0f1a08fc2f587938f2601cc83d87491d02002470c4793905a2bbc6da42f9880615d48a780a1000e045c80a80e30082042c0ae815f22064d240f0831f16de02d420d8b6529c6054c17c4457971a2abc22b8b8e85f3077c17c860b8f260ba430582b085d31e5c174929a8f2f296417a8a628c17012c4ee8aef0c151e4e332864485f30cfca6d8644847f1ddc17c8793047e0b845d8824116bd08fe5df8b53047e2eaa3c9cb5b17590be617c82ed05ce2ef42a48b5085f31e4c17c8bc70a922d523c9cbb3169e08fc5d4478d8f1a347c5ea478d8f1a0be41768bc48f1b2edc1738bba83bf077c3b182b1040a3a723bbce7d1b664d2c74c46458c8a0ac23b1c1df1e361c966f8934b1ecd02860038091014202bc054931f01bd192e37f8a88871f29d437b8a7881bf0edc4f940c98f8a453ca1382d30ca50286050857508061f140488b5704fe0a341478007235206cc01187e10192037c05a81730cc2198c315950a8193100c06480ab03160edc3d390e71fe61d543298724819302d40b98bed161d02860818007080615d48a780c9014209cc13680a30152469c052809106cf1ae4427838f031502962d085a3079a0042050c103080615d48a7876f0eea028413880df255502862ba840302061dd40038117202a453c3b780c906ce0294048822f063e479c050914b039e1b7414c854b0b420f2439284c51fea0e640fd8a7f150a192c532472582f2189a050c41b202a042c392876301411dd61408195036a06ca050c18b053223347fa81b704060284158839d03f707ec2a6854915351d8e44883b716c2077c50d8e4f028e3dba392c41b021605e4156830b0e270ac4025866b8bd6077a305c2071b8d0d9e0038117202a040c2018575229e1dbc06493f9016a4aac95c801d013206d415b828101223fd411791e70c16167c1b382ac8c1718fc18586130562012c368868a8b170ac47ed839f9caa3c842c58df68193040c00384030aea453c1cf826d234e032438284c1a6261e342608c828193040c2018575229e09b40518069126a03221cfc103080615d48a7876f073d040e1448102873f100c1cf860b24122c4c06f460b873e001c0af815d022e405420185750c16073c33586b9990608bc2e0466b8dba152c313c30b02c9182e003815f022e182c44881588c17100c2ba914f03660b0c0ca80c8888f1e84158439f800e045c2018575016a4aac00b8095036a0a04117815923ce1304382439d9be2189c78d430b94b6182c17382f914b1098639986d122dd040e13e81ef2725037e13891a90ee903261db86b8814314640ef4007880615d48a793f90192096413980df0f8a001c08180970132029c05086130dbe17041a78183030e4c7c2a7826100b20c2c1a1851906d50d0e6218e591c62043c776430b954e2c8c22a8b1e84c300742018cf523e20e6427684ff0735040e0648259080615d48a780070082037c3e2826d04e64fe408180ad263e038c03180b3083610a420787cb04c2261c3f0836b04d70fbc3e28187099e13b420486d90e5a1f3c3e685c10d0605147e482210b6a09ac8d28e3a84d70e1c87b8001103e36d2130c20103be37c483d8f1a83bf077c83d8f2d15de3c920efce0315de37ea077cea71b7209ac74140ad833a069c01483cd0b49001e06f857508061f14064826d04e609648a793f90122001c04c80a10c26060c13080ef0b41)))) (q (q (ReplayFast.packedGroup 6 0x5dc181833b0b321dcc820905b0cea0d2c33790270b8202040ef84570442073c5a2433b8806001c2ba86f90d820ac40408ff109c61b3a181c04301c6037c20180410372001c18186990676343c96b433b8082145c04c80b5081e4d6c1c183a3003e01640d7430385da05dc08b804301c6037c0858403008206e4003922f22321cbc4508fbb0da21b0496b8099016a106c38940df85da042c2018043008206e400385750406068c2ce859b048a1be4071815d02ee0c0c7f88307061e308c28b93f9080615d41cd83dd01be4b5a183c39f088d0c0e122851709fa446439787330da2198413e92d7013202d4014841b0e261d8c3c681f7060617ac4298919058e367a181c7930eed0bb600382ed00850bd62018041037201a4a5c866c85db145c0718c4885cf413485542e5a13e075e05b83b701620e9480481af00321bea06fc4330989010e17280df02ea15d420181710086001c0eb832d05ce0c441b381af0032007c17642e785ca010c2ba840301be075c19682f51096453c003922f079a1aec17280430aea100c06f81d7065a0bd40b8914f000e4fe417342f58146427a173c1af016a00643bd40ffa05e1ae206fc09105ca03fc13680a9015e001c28b866101bd056e1238a3081ff010c0eb8091080615d48a780070a2e4fe407f85990cda1be4174800701fe166402181d701220b9428b93f9080615d4025825707060f841a583c702b5095e42e82491099056e9fc80070a2e100c2ba914f0b3219b4085838307c20d2c12b89dd0e264b5c20d8413016a056c0b9876f0db2285207fc04305ca100c2ba80ff0d82045c37c40ff808648bc1e68e5d03ae0b94201857502ca037437c922f079a39742ba809701fe1c9206ec10b080615d48a7800722321c4c20d82e7126a02d40b980dd0ea90bb62018575229e145c9fc859907060f841a583c70ef202d2021c2e50216100c2ba914f000e145c27e93f90afe080c0d181ad0b3a166c312866d0df20bd40ba817110960c0c1768cab07360c1c201884b229e00a449a8043045e233419d42ed90b2215417688748607100c18183dd07361c4c20d80b5060f0f1c33c86b88607193c86b42f58aea100c9fc80070a2e453c2bf84fd040618942ce866d0df2166c0d68091061602442ba840327f2001c28b914f0afe13f410186250b3a19b437c859b035a06a402583230736012c15885eb098d050e17a814314c20c1c51f42f593fa27e41818a0e85cb024431384030aea001c0eb869d05ea0b9437c836784da15d4201884b190e145c177884f0f460d9a177c5750806212c8a7922f1cba0f341368575234e0de41ae82e781323bc496b42e5800e0bd40d5862703ae1a7404882e720d21834171c2e305ca0bec1778a6285cb29041728a4285c727fc4fc82e314010b9e00382f50356189c0eb869d0122100c2ba86f90c1a41344ff8a0105ce283a306c2b100961e9450f42f58c4e075c2018575229e001c9fc82f5065a06bc00c877b27550cb65ab82b703690bd6003862703ae02442018575229e0bd42cc832d25ae1a641a5866f0ee648c4345432d813202dc1db840f10c20e0a17ac62701220cb40b288050c1a280417a89fc865b189c048800703ae1a7420185750afe1bb437c8ae906591a762018575229e145c9fc917f0d39189e04893f9000e145c2018575229e16742bf84fd0406189433681a90f4e189c50987c71092210c438854d06851f1e3d380070a2e189c7ff93f90aea16742bf84fd04061894655839b0f8e0cea313c7a7012215d420193f9000e145c8a7859d0afe13f410186250cda1be42cd81ad0c4d1e9e2ba8403000e145c8a7857f09fa080c31281ad0f4e0dc43b78c488f4f15fc00381ad0b364fe428b84030aea453c2ce84fd0406189433686f901221bb4185832d865a0ac402587a58bd60d0a336c0690cd9189641e886b187632bc60a41cb839602040ef8625148629345bf8a40871f0e3c38886ff154119ee0ef860d948650bc52642d38ca619ec1698c830c191e8e64187a1a0da17023cbc71b0d71199620d871305d30ba433247658f8a2dba12fc7330e56057c817810926da097c46647558e5e1ccc36c908e8e0f18c46d9423b8aea453c352869922fe194ca2d40ad902e02b211cc23b15f208e456e423b84762bfc3838b008d87138426d85191f050bce3618bcd176a0bcc5e04725880624d4084902f0ca61704169822e8e131c24121824115b91c2656d824b15f11be681792db20291bbe57a8aeb15e62dfc57646cf8d9e2fe43888bd88c6318c473e46cf8e161c243818bd68d872c9458882ed160d1a2e800884d20c6077a312ca6b153e0b9c53a41cb9546072c77f8a748c170614837818c859b28e41668a368a972d645ae8b7116fe2dca2a3c9a5138e1154447452f812e1b0a0eecae1165e2cb45988b2b03ba2bf227fc0a721310e7e40b878c83bf00dc1028080815b077c056406d805e01b2187c46b27590bf65438a850dde2a2211fc069012e24d4a2041df97b61be45fc86f517ad06e63269358815b0bf404040a18806453a003c575000e0284020823f220606e405180ac839f14641cf85ae8373077c050823f000e045c20181b901c615d467a942b07320c3c37084ff039e17042d28221040614bc28c8777073f17a41cf452f8a320ac2187c1df047e15d420181b90f8a0284071827f0fc2) (ReplayFast.packedGroup 6 0x4fe428b82f50436059c0cf85750b4e1a8406e83dd09220b741974167843615d4a2f825721ae007c97140a1800e010c050840306de059a0b5c403008206e410d945f01c2311a0b3c21b0aea0e0c2d340a1800e086c021866909da02820b0c403008206e41d2914d00c50286003821b008619a400c88170a2e017c32e85750b4e1a84050819f01ba24744bc902701cf092401b40a1800e06bc00c405f9fe2039a021c0190082001c1e683c90b32228402180a10a2e100c02081b904364fe42ba84451fe2039c0b0884b01c206040b6805f00ba1c6419593870dba0c5a0b0c403008206e40b381ab06560cc419c817302c205dc02f87190f9609dc8114167880601040dc816b00c201743e58167229a1c6425b8b1282d7100c02081b902ee05f40b58339066a018c38c835d20461f2c25b809d0c45039e0f3826906e6039a050c0190086001c02088a107920f3420181b9088a12440508ff10dba4b5c2198b13098a45340eb8153270e0a641b982c28087001c0f784a90a2e07cc00380190cc215d420181ef109601044508599079a06e410d8375102e0384623804303c201641178245061f07c401b40e181c2005496f914c83e7103c0f7c00703de319427641ef83e6001c00c83cd0082100c2ba81af06561bcc1d183a900b2016c3b2818a835f038c62340e781ce0b0a00cc1af000e00641db83a503dd09762ba914f0b461acc51041ef83de132a0d7c00700320a0421890090945006600c8007035e314412e809108060edc1d0886104ae32aa0d7c1af0032001c20185750b3209748a783e11096103c1878366881f0dcc00343e1880615d48a7800704ba16641e481af003207cc187833b06cf469c382433b8f8a1b84266430f880615d48a784b708660d9c2e092d706aa0c3a190c3210e161c4454f432194ea1c0c53b41f3800e166410d8269069506be003821b0aea06bc2d28007035e0064628825d03e6145c10d93f9080615d419685a707360c843b841f3800e086c0d78669003209749fc809103e5095e2348d6283e7145c2ba839b0676095c01b41af800e086c0d7825d0032238c1e493f9080615d42d186b30d42184c21984c50f8a07cc0da84ca83e7006420188e3000e09740d7821b0b461acc9fc86a10c2610cc0f94367887218d2177d0331ff206da0f9c269248a1c120f8ca49047a29520ebc269034a14720d7c00704ba006447183c90806028437086dd25ae10cc58984c502a60a641b980070032097405086e111c61b7496b84331626100c1e484c502a60a6413492670b32086ca3040a1880615d464187a1144d00660508007043607c433484030aea097400c85a90d420c840e681d7036d0066003825d0142086c0f8866927f2100c2ba851706ce1a8419081cd229e0cb40d785bb0c26006400f81f30e0909f610d922e83af0adc18a40a1800e086c0f8866909da07c4003821b0aea1694003821b03e20284177851704fa0d9c3508473082e09bc09681d686cf001c10d81f1245d09f6003821b03e219a401b857521ae007c033809110ba2134971842b20c90286003821b27f215d40348cab014211bc238825d22fe4b5c348425d8436097413e828903de4b8a177c007043607c433484030aea0d9c19d8cab05de53e21e3c24b17290bbe10d857518a20bbc82b827f07074c3435c42ef81220e3c91685b916ae0bbc07782f904b10d9e003821b04de0d2e0968338867748c4813431596ae22440f78fbd0386171217cc2f909aa138474d43038122535a129c25314510be675284db1d310bbe3b5824714510bb640b86ce85cb09ac12242a594e61bfc54c426b8e1e1bf45504259952a153451941f1800e04b40f84253848e08f451542458c822a5a0f8c1f1000e09bc10d86b30b320c5401181d683e3100c2ba800704de086c9a785a30672145c19682e4800f53d400341cf97262e0c1708b8a81bb100c02081b9297200a41528caa8087100c02081b900c6439c0cf80d1270d001e0218041000e03740e781f104a606ac02e41f18086073c06e80070806145c2ba884b01c631240af8610839f03740218007039e01040d282450806096413681ad0aea212c37c83790f2e0bba0e7c0dd000e145c06fc17b02ea312206ec0430082001c06e81ab22060374021800703564c7c02081a5048a100c0d684fd0aea1be406f8683039e02a408580a3015e018c01481770d9a409c2a38399127216ec0ef86d704d60bb43c581f126a20baa176c4d709ba1bc4416426ba5960ac20e7c0070086010406e85750806069412286f901be16640e7904106963fcc00e89ee839f001c021804101ba06ac2ba8403037209640d282450df2037c341931f04da145c34c92d7013200a407187670166018c20d935b1626113c1b5898704d60be4117813f23ce1b1425940df84da06b412c8403037215d49178e5d079a0d7404c809525ae0c3c34086f30dbe188a06ec043000e100c07180dd0b32037c820834b1fe6007405a40df80860104176857527f2001c28b80df039e4b7c181910301ba406c2cc901701c6042c3b38699067600741e38caa8677199405a40dd81be010c02082ed0aea4fe40038517039e4b7c1818403245e39741e688a10df21b0406e81648607100c02081b900d2091404b94b9033e032402e80ab0d91073e0d4910281bf037c1768043000e100c2ba80e3022e)) (q (ReplayFast.packedGroup 6 0x4c0e08da519c507061bb8371000e431c93b817b26ad018600383ad00c103160e0841880c3004c003804306ce231c10d8231035206b40da857f018a412c030830b00360d6486340c58026001c021821d06ce231c101821b046216740d481ad0a2e143c27e81b50aea092c39786d90da240bc96b82f3021605bc0ae81bf24ee018c8f8942705060a04437822f063e07d41e880c5088210642f5841b1bbe3c24a0c81d10cd61d6c784424b89d605dc0be8c48836b010c10d8367000e004c2ba824b03522d5c0d385a1078a0cb40da8231057e1cb4399902f000e0ec417981770615092e021821d0406092c00383b1002602445188a8104c215247a18de528a235da125c0070086086c10e801309fa06b411883b1012228c45438a5d04c20c1473681bf1a4a379203dc091150229c4518854904963a42021c367000e15d42d1922f2422453c080807b00860f3413b86d125ae0ddc20b81d6850f02641ae404386ce168c91783cd0aea48448a78007020209dc36892d700f6067c1f384fd1896004c02181d708561ccc1d68065004e05f4140927683af4b7c14340439e8637947a68f5500863c3a0cfc1e7033e141c9c3406580c2019486341d19bc6377c6f081d11b3906fe6d88e6d1cf501ee00383670b4648bc13b83e709fa48442ba8c4b00260ec40f7843700f61c7c1968205234501ee21b800706ce168c27e8c4b245e09dc1f381d7035610dc009800706ce168c27e8c4b0aea07bc1d89211229e48bc13b86d125ae0f9c1e6857f00f640bc0df407b8aea48442d18007086202642df807d00f5075e0038013205e075a21bcc6506cd10c62dc80911a8510ae15a84178132431c1ae44139d16136c747440f9a52297a1b3c013000e0d9a1f0d033075a3fe45b584ba874b0b7c6ce436782ce09f4181c5e90bda3d0a170c30305c214b217ac16704d20bd4322836706c60c9c3448a77152e05e40b68a0f022604440a48d9c870736c424c8e8c86cf3a2c6d893911cf50cc608983278bd63cfa18bcdd102263c2a18ad2a901610c0e5d38b950dea2e9217ac6c31432377c7a08f091fee3cfa170cb4d09dd0816102804b040e370a156c3ad05f90a261d68288850f40c41434289a4ee018c15787e8840b08141058db0850f15d41e2831e84fb3a2c28c8e9084ef15d41e28e1684d337947a68f551e1e3fdc76c42619aca3c3c0ec8e7a84b7370c3ad8ec2815b13b405642458562370c76a8ec30c86355a00dca8714ba2a2453886670dea006a118c6451db107de7a48f531af63c5475a8f5a83e730dc65b8cdd19be010c67041ef9e8635dc7a68f551d6a3c3a0ebc3310d8203720e6c091150e2a1438181678c2e3d22068c0d10885052e8198a130d8103761588dc31daa27747618043805e2002003c5750806001c2938cf5008603741448b8881bb100c2938c790cde15d467a914f0a264fe406e858f0dae43042b28ee30c5646a4545861281bb100c2ba852719ea31e48a7851323224fe491682ad142e1c6c9f9826103d2430421b8cb08087001c2ba85130f8615fc18c85a107c6010c41e886b187614446754043800e15d428985a1079a100c2938c7919ea453c9fc80430b1e1b5c36e90c10aca3b8c95491a9075210cc49a86568087001c2ba85130b420f342018527063e006658986f31269001e0218d0f0806010c02081b9000e4fe400c80dd0d621aac34f86b70c26059c0ba817b2941037600c8403008601040dc800707c64fe406e85331896145c0d490bd02e608c48c440dd8086100c02081b9000e00641f180dd297600740a5817302cf4d240b3417382ea060424e414b84360dbc070834081bb100c02180410372001c1f18575014100662018043008206e400380190d624fe434f861301ba00740a54019800e006406e83dd0aa5040e26b8e808033001c1f185750b42145c06e8019000e3c0c20185750cb6040c0d686f9115600dc04081f7168a17ac84e4103800e0f8c91740dd8806010c02081b9000e0f8c9fc8575215e435c050c46508c64b5c2d04043800e010c06e83648087028402180070aea14cc20181030d3e05ae0e692988207010c2ba800707c61682050c04302d6001c050853302060a1c5ab81d70d6205ca0ebc10304fe001c02185330cc62d5c143816b043a15d414d8f030afe075c2fe82db076e06fa0ebc0a102e5040e0218103008605ac10e80071e0615d414d80a107c614cc9fc840303ae069c7fc81ef07ba42f485690af0c7e0c54245830283df3c0c80a821d0afe52ec048887110b2217442a8b7f05c221d4040922d071d075e021816b000e15d405083e30a6605cc35885a0837f02445328a71150e2dfc5424173843a001c9fc90bd0cb652ec048887110920c9c42e416b9dce001a0b3c7e106f1037603383b70ad1010e00c851709fa001c9fc857f0142037402190bc81bb0edc00394bb00ce15a2050c4030aea453a021cc2101e630b43124019a99a001e00c8007008606fa02fca730e222a52021d3f90032145c02182f5000e086c33480130afe017c05080dd06de059c0b5883d0b0a21ac6758c6119f6137c83b416b880601040dc857501c2095c9c390d702a600748a5416786de05aa06ec21b080601040dc80dd02ce05cc12d832e82e707842018041037215d412b90d7003a09f435092d708660cec2c984bd0d71037620180410372) (q (ReplayFast.packedGroup 6 0x24402a80d10afe21942ba85a1078a0f8c12281bf0cb203fc18581a10aea16841e683c50c8e033438e86b9051e05bc023836c819b1cbc36c80e5053203340c541bf81223b8c40b806509da0c2c37382a4836b0a9450c841306c61dac0d2c24114a1067e3258a70833b1c5437e8a7882df15d42d083c5051e0a343e28047030605bc05240ff81fe1be414782d281a3009c28987c3000e004c961915122b20f8c4b58c790aaa08145224055804e001c289857504360c6425a86a122b20ebc02a807d1cee078c197923301a1056e04e91ae81a30b743cd829c80fb3b8c3c181e9036d01560138513096a15d414d87c30122004c003805500f70194276881700bd01967a48f531bd63c543218d7a80ab009c18c8513096a086c8ac80650aae0152032c5750545015623e80268087060c9668188804f15fc009800710ca010c1b386ad0d5615d402a81b5004e3c3c7488f4d1db2507c6f240278026001c1b3857f10ca010c35586ad004e1ebc39383ad00aa15d40da871b0d4a01eca4d905f02f608142918175037e034462440558026001c1d683670afe219402180270e361ebc34c86ad0d561a0c2ba828b03a2385c1ea805500ca01f47a18f0f1e9a3d5420f85b480f7004c003857506ce06d42bf88650086009c3d786ad0d5607ec188817502d208a410081a50461019627e857f10ca067c672807a80ab13f42bf886500ca0ec40f7815b00f9009e1b3819d0ece004c003857f10ca010c1b386ad0aea009c0da8205033a071c0e186a50d561a0c118826d03ea0eb45cc949b02ee069c02a8c4883eb004c003857f10ca010c1b386ab0aea009c0da86ad040a1a0c118826d033a070c0e394330e621b649c383ad173e2dec5cc84f920c216dc2cf809b078106760e3857f0026001c432804306ce1a9456540d18aea069c0ce85a522b20f3435c8d3b0f8a183c0688b40838715fc009800710ca010c1b381c7038615d401381b501220ec4538949b1e863c3c7488de51aee0924a2841c396ae224438b82bf04e23ef40e185bc838f07d41b381c70ecd07d62bf8013000e21940218367004e15d40da81c70d5a1aac341823104da0eb45b041c7804e15fc009800710ca010c1b387170d4a4c7c33081b3050209fc27c847a837f19447a041a587060cc419381111b3905be05192a882b738b480183b111224b3c0b78abe804f53d40038027038e06ac2ba8367051615fc00988650086166c27e86990d5a1aac0f980dd202e01940f0815b07aa067c36c87310b7a0d54174817715d1056e2ba831e80cb02440fa4027800e0eb400980070afe2194021868306ce1aac2ba828b09fa1ab406e826d02b60694013828d00c9069600980070afe2194021868306ce1aac2ba828b09fa1ab406e826d0d3207cc96b815b0b361c5c70b83d5034a0a3481882051696150c5cd41a58b3615fc432842b101206920adc575000e0d9c145857f00262194021859b09fa1ab435583b10122095c06e8a7102b60bec0df426d9e863d547878de51e9a116c01784d302264522130d00302ea38b212bc3b10122291203ecda5004e2d8c96b809900f9092e304903a83eb0ec427e81ef00c2071c6a041d7969a13bc5ae41cfa066415c8d482c100b9070635e84ed0cde3f6a0dac3e729f9069610281cf046101ee65b8c77194e01ec61b419f833e4b5a03dc2110e6d01966d280270502092a030ca850a822a0a021c5750086101403280610dae4a62030c57500c201ec2d04101a3524d2203dc06100ca010c202800700f503061d6873b26ad01ee2ba85a704363ffc1e94061800e010c2028065079a01ec2ba884b0b46323410d8fd900c101ee1e6807b00ca010c00382770b3a192437086dd25ae075c0cf81a501820a2203dc101000e0ed40328ffb00861014009807b0369040600380650086004c28785170762284c08081cc80f715d4196406580861014003857500ca1b5c397872d1c2e320c2dd84e5263e14d42ff8c9f16d22b2c95540658026001c2ba80650b42168c021840500f6453c1e681c10dc20eb413083e1036b2d840da41c18aea16841e48405000e320c2dd86b90a6a0a3c19d860f1395019600383ad00c904062ba806707ce0e6a032c043080a15d48a780071c2e1b7496b810100f601940f381e1270e426c863914d086a027406940658026001c03d8043080a15d48a7825700ca167419481671fe222aa032c4050aea453c70b86dd25ae095c080922f03ae01941e6826d218e49dc1ae817d02c6105426241b59eba0c0c748407b800e0ed403d8007008610140098575036a303c2d181a716ae07343ba8270836b01ec00380130352416c91783e7039901ee00380130aea06d4607807a836b145c2878043000e004c2ba81b5043a167413e809106460e6a0dacff1245e0f9c00380130399010e00383ad008501868d492a9036617e40ca831e808707d41b38575008601842d083c51096453c1e681b504c207020fac00706ce15d403085a1078a0ad41d681f485e750148de42b584fe1b6469d872d0bfe19820fac013000e010c10e820304360d9c2ba80610b4208c41e2914f079a06d407f81f504c3079c863833e83eb0ad413081f506150ad63998b61099e3d0c6f2948d1e1d098615a824b81c649da0fac4bb02de0bca0e8c28d06a60d3c30a406186ce010c0da81a900c2001c1d681c1800e) (ReplayFast.packedGroup 6 0x1a475d917f0476027c19484190b3e4552004c0af040a0024051934b1e7e135c7a540a3840a028a02fc0270022144c02a84b5015640bc36c81eb00621594294920f0f8615fc009800710ca1ccc93f84cf00be03160578205001218ca055c013000e02bc0138513002207ac01885650a521f0c02a84b5040a483c879857f10ca15d4396854f0e6210f434186a5099e032c0df80ab0012027c0a79426815f0fcc1fe8f408157009c3e1857f0026001c43285750d720fac1e8800900bf38cca204009840a028c94388390e923d04721836b001100c60138513002207ac02a920f21e615fc009800710ca15d432c86550062155405586d90da21c5c30985a1078a0f3402f85be8157009c32a86590026001c3e18513096a08140f5920f21e615fc432857518f216f41e283d107aa45642d0833d06361a0c30980cb00be0a3c1ad844101324654a13841b00f71d6c062825a80bf08bc863829301320722018c055004e195432c8513002207ac25a920f21e615fc009800710ca159c29480c9051e1b64220805f0d32184c018917f013e106477280ab015e12ea018c013000e009c3e1851300aa12d410280a30026001c01387c3002207ac2898055096a15fc432920f0cb2159c29480c90db2017c39182050d06032c2ba807b07a211643e291e70442038c9438749005e018c0c380310216034434981d3229101ee0098007004e1f0c00881eb0a26015425a857f10ca483c32c85670a52032436c805f040a1a0c06590f30caa1a6430980e3000e0a3c220802703d601ea065cf091e1637447618f0d062e0aa403940c983d6453493b405f8aea009c2898055096a004432c85a1078a03fc93f86550026001c3e1820503d6483c879857f10ca1ae4340828f0c26110402f863301c601ec051c0c51b8501ee8f880eb0831017e04f80c880ab004c00380270f86144c00881eb241e43cc2bf886500aa15ac2b2852900f6081402f81950146414c06587990cde1b8481d86c90365032e8298405000e009c28981eb0ad615d435c838f051e015c4e5833b08d6438481d92aa8147004c00380270f8600440f5851300aa15ac03d8205032a017c20285650a52483c2ba85a1079205f481786e10dba0c8405181510d6a04140658177098906567a98deb26963c52051c2050642014c02b8195014637846e18db1090a3672051c75b08364aac27880a30149065678485ed1cf505f601385130aea16841e48405002207ac2b285290026001c3e191e70d721b2c83688111e9237aca478f1480bf205c276817d00be3f6c36780570cde48b40e090e1051e180484c417d9e9237aca468f1480f7009c2898619002101560138513002207ac907857f0026001c432857500aa01ec4b5902f0b420f141e48ee3235206cc0ca831f0aaa12ec7e7817d229a12441cf816481a33d2c0048e4480f7009c008851300f6033631581eb1dc621043b0828104fe12ec11785550b7903166f183a51b6101ee013801103d6144c2ba85a1078a31e435c855504fe01eca72946e80f709fc013801103d63b8c517948928dd0156289821b00fa0c62008c0270f86001c048801100aa0a7c1b24055804e004403d8007075e144c2b581e9080a015400987c30aea081407f81b5019901ee00884050aea009c03d86d71906148c8a78013000e43cc2bf88650caa41b488c86990e462bec309407b80aa00440138013000e1f0c048840500f603140e186dd01a20c8481d8205205e19c406641c398f2155c1c7407b80aa009c3e18091000e144c03d948501a3009c3e18013000e03444b58203205e3b8c18580cd9b863b0c9a58ed480f7015401387c30122004c003807b071e03167a48deb1e2a35ec985945080f7004420280270aea001c28986b904fe22fc13f828f080a0f2419d843f1081004601387c30122004c00385130aea004403d83e30a6645442d0820303860e3c916828f051a011c01390f30afe004c00388650a2615d41f185a10d621a7c324861322a203340cd8533245a0a3c1d784410ac616dc6ac801d204e123c06241c39e9237ac78a8d7b006e0fcc943818b806653ca03dc055004e1f0c0098007048a01ec0c581b5804e1f0c0488007036a069c33841b5804e078c009800700aa1f0c10280910a2615d48ac831f0ab22912054c291045e0a8203dc0a900f6004402a80270026001c87985130afe21940c581e30d3215d4404902f0ca6406c1478291087a0f548ac809f008e0c920c5c011019b009c2898007290901ee0098007004e1f0c008809100f502a60098007004e1f0c02a82450022024428992c306420194396902f0616069ca424011804e144c2ba801103d2078c2ab831f078a16846e280270a2615d400980070f86024402a80d10022078c2ab831f078a16840d3856112d609142de831b29b100460098007004e1f0c04880550c8e43cc289857f10ca0ebc2b38529019a18ac00885330d3e42f46e28ee30c260a0c13f92a9088248b4404822f0832123c0da86710101004601390f30afe004c00388650c8e033431587c300aa25ac0c586990c261c8c1228513075e159c294809101a215d40df86710342026405483d107aa0da40089195008e02bc06140a98aea479c35c906d29c202a402141bf9012194c80d814f0469062e048881700ca05be27682a4819b009c2898007075e159c29480130f86))))) (q (q (q (ReplayFast.packedGroup 6 0x59406f9349081d015e0108041000e002400992110b46145c02b9477220613cc0d5805b0155015e020817502f63ffc8af83a90de64d6c0594021800e00240098ffb2002024402b802103f5015e04893cb013e015402f8c5b02da04941a1402180420244009800920023ffc00382331ff64f2c0d6915f00ae0edc5b18a53150616c47d2405780aa0b3402f8c5b02fe0c74a3f834280532cdc1b585e70685008600980092002001c00480131ff64f2c7ff80911e0e094c01b804b00be0b9c18681428027001c00986470c921b2c67e8d190ba23482009c009000e004c03d809b004200a40cd81a703ce078402b84ed060e028c1ab910a80af07840cd8095000e010402c8fdd0746527c2d083cd06d100a6003809b09da010407182650052068402b86f3014e1b3202bc1c5014900a6276830725563fcc16d4021800e004c03d809b009208cc00481a30b3a16542878517035206b440b84ed0d9e008452a8a7314660964560402189da0c1c020823300ae0f5401486f301c6018c16183970042028c1ab8639030d028e24a901480af0104051805700d20a348af80ab87521bcc9ad80b480d319fc80a80690651028e020930681373fc404a8ff9206601040d9900f0cb6198c1d486010c0501ee0098009012201ec0d38b5711220594185823f202901ee048800700f6026c19081fb013f00dc8df8f7a8137001c2bf809b013b1ba4371827f0bfa197204dd033008d02561e294f680f7004c0488007001215fc0d6816500cb0c2c3728047876e006a009c009000e48442d1850f0a2e004c02080471f6605040d583a9101e02b2023c65b102e13b436780370466075c5ca824316f9004e2d18517001202440b28013028206ac190867a8027168c04885170026196c19040138122001c01b823304a5002610d8e5d0012004c30286470c9201941f18135093a011c19b817f26d50196628821b0b4613f42bf801103e60bc465f8c3f230a31ea023c21b0b460eb40038f5906721b2c0d58b631eba3e6477b8f7a80270024628821b0022004c1b780e1008e4e1c030c0950681017e0ba817905c9011e009837304363144004801106de431c06040138436168c00981ab0695009e0bb82ec8027086c6288009035e00462d180071eb2145c1d8809104ae2a1c0088a7114264f2c0e6806129a600147bc40118e16039a004cc510436484400483a1037201041db40098436045400380110436168c28b919d07be143c908881709da002402081af1f662a3419540118436169c1e685a30a1e4844003881709da002402081af1f664f54195400981220edc53f40078022009c289857500120f3c8b6800727020d941bc801f184d001e003857f002621940048575004e144c1f185a10d621a7c87985a50062184c1e7801122da3ffc0ad929907aa017c0f58fd9051e011c04c832480bf15d4013851300120f8c2d2801122da16840ad929907aa001c2bf801310ca1ac434f90f30062184c85e83cf06261f0c101807b083602ac1bc8c8d050646a4954844105e501561358a990dee2a52004c0270aea002420280111096004c003857f10ca144c94c86d700be21441bc82b7055e0ae473b91a900a9017e2ba8405229e212c8798513017e086c18c825d079203340db9245218210d404e8153098a05fc0694009804e1f0c289801100be026c0038013040a15d418880650e364a642bf886500621a9487986990c2600241e8809f0212057c1d9406580be004401387c30a26026c0038013040a0194132800880cb004402f815b0026009c3e1800701220194051905f0b7a155c2ac816b8b562a120adc3532459028e003802701460ebc73b4151a7821be20a4c3d129f104ee9bd938c825304a41a34125822e052208ad4bd0275041e7f882ee817f144c05f40ff8c9a076a075c2b702290346200858e819b0abc42740cb9d8e4222064c069024902a626e83b881470044998805e813715d410d84b50d4245640b5405f8022009c28987c30026001c2ba83192586168410183c507924a64425914f10a240bc02f8721014607ac2b285290012026c954825f020d026e0d0809b1b81028e0088575004e4b0c28985a1078a4a6400980070afe21943e183190792212c8a7902f0406028c8608e330013002431940a3804e001c2898011063215d42d083c525322144a42407b80f618ca02fc851191a0de47ec91a9057215ac02ac3af228205d418a4031852a02a2008c02721e6144c3e1857f0026001c4328575002207ac907803107c614cc14d85a1040a1ac434f90bd0c2601542028365232e194c00f81b31dc61594294805f0dc2028c064875b04b637ac6d88d9d06c60b1c4a840c98836056c84340a39e1239ec78a8dd107e6088c87292d080bf15d40188055080a4e0435c40558026001c01380110f8600c42ba851303d6483c879857f10ca01542b2852907b215fc43283e30b421ac434f8613217a0a6c102863301461d6c20d805f01570a3c220919480bf0f8c2d086b10afe21948a6838c80ab009c289857507c6168429980cd0ada3712018c027002207ac2ba80550062101436b86b90ece148c20280270a26483c879857f0026001c432865522321c8c34c8fe71d2d00c60098007004e00443e1851300aa12d410281eb241e43cc2bf88650aea00c42b280ab0da240bc2db805f0d061a9406586130012) (ReplayFast.packedGroup 6 0x196c1c740559c2a3e7ca068f3c8027004c0f487828087001c004904f01220e3c32385970406144c00d80650a1a0f640ce82a509261e0c469804280531ebc1db816a80370024014821b000e006c0488007209e008410180070d0618ac35e86750ce6522c02b933100a9015e1df8095045637d47b5805726be394a02ac0070122413c2f682f902dd00a60148007046602440048513000e413c276881700fa0154187401b806e006c050cf211bee53747c0402980120284101821b1032167c2cd80070122413c01480a30f5e0c44800805503f605e40b6894501de09cc053839c81473bf41c740a1800e0244004904f005202843d78020805300dc00d80288143041c1c7409b825e528404c8425190e02da04ac2b1057602546e98df51b3e37bc693857306f61db204ac09500de1d247e4809b041617ba04dd3512292135402b90f11afd0256015802f1acd00a66fb8f811ef600a4790405f80be05e40b68181020a0dac040ca0d0dee284202fc05502d205d4082836b0ea61c3c37e8b3880b709bc19780b1017251fc16e841105224b5a02bcf6b09aa3dca013cf1b0b9e3c7a008c4ed1fb5002600492c3043a080c003805b006e011c004805b006e0c640408513004e0f8c2d083db2586001c119821d0406025402280110122026c02f841b0142176402b40a19c2a1d6c79e409b87b6004c0f481a706164f0408e852e80b7001c0048513004e0f8c2d0867707b64b0c10e8203012a016c008805d00cb026c0028064813739ec6d894291d29016e02d805f0836026c2f685d71bea02763ad8f1e8137026c2ea8e7d0eb636ca04dce870eb636f202dc09104660c8402d80130ac2067a02dc05b00cb39f46d994291d41016e2ea8e871b7a5034759402780124b0c003821d04060c6402d92c3000e08741018513012a0c64008802700ca17b42eb82b11bea3dac78f8ff71ee50196048804b0e0e01942ea8dbd1d563fdc75940658466355473f868914ad016e02d8037008f011c031cdeb1ec650a478a405b80b601762f685d700b33d1c02c8f1e80b7012c38380051d1a39ec6d88ff71d1d009e01b805b0037176470a8f951e7a190c6cc40138ed62ac40d24011875601047e581eb00c639dc0748f011f5d00260089509003600441f18009050a005402f8c9902e6001c009806527960ab200ac3e307b60282009c0090036001c9e580111ff6004c1018027002a026c04f40159ffe0f8c020934906f20a3c04e805d02e205fc00a849b093a34e480c83d1075102760d4819b012a16840e2949f27a9026e1db82fc804f0f8c0b9809107a20f6c2328463008216840dc92d680273ffc0038f0707c648442d18e5d0b4e143c8af81730af2004c02f80ff07520104800802704a600da02fc49702f2127a014cad91b0d009e02f82e7004d006e014801b00cb026c01b401b8036002401480810022001c051809d0102001c052820300ca06b40d381fb1c1e3e9468b8d151b2608b44744065800e15fc03240a587c615fc45985a70026072a051c0290012020400880070122027604e8203013f016c28c8e0f1f32503479b409d80820f8c90885a30b4e06e428b83df0026467414386c08137059c023c0051bee461479040298022006c1f180070d9622cc33b85a109fa080c05380ab18521cdc78d402799820ac200dc0070afe40cc04e80271fe2006c1f08090804f001c04e809b012240cc2bf8046802715e416b835725424f02008c01104c2001c00893cb00260024014802709da0154052407b8fd24d22013c029000e284c28b85a30406009c17a4059a30a37d2013c027000a1c1c1ce85d30bd23e02014c181012205a40ba8ffb000e4f2c014807a804313b402a401180260024003801107ce38b49678ce5043a22cc2d38acd0232168c2bc82db09fa145c11983b100423f6c22381f70d8203e40d58b631ef5004600980090022016404f80a2814b00dc0b380051f0238d47bd40a384060bd400383210146001401b8d871f023dec3b48df6813f029404f40ab8b9e17a475040a78bda14642ea8eb8813f40cc003857f013e1b9400dc3e10762006a052d033000e101c2ce85950a2e197413f8069013f0c2c01340598022004c0048007013e1ba433b86e3051a09fc2fe86790a6e19740488203000e101c2bf807b11560ca42ce80a516ee01645bd40a5804e09a4178839c813f02440098009013e02440098ff107c1009e1588005046100460098009020e004401380a3864201ea013c0130012004408385a309fa001c2bf80a5004e06ac36086e5013d009e00980090022041c00385a31eb2145c287857f01461ba48b1835f265201ec0718121004e061c26780c505e20dac57286ef047203ba052c0dd05e20ac2051c01300120044083809f8d9601ee003857f02ce077c178805b9f02015e6fb94291e41004e00480070afe004c1f390031c5a4b3c10e88b30b4e05d408c85a32782145c11980210d96111c01b86c10356205c2a581d7078d008682d814b0102012c50c82e08027002400980210082015c02d807b2692205c276837902ca0a3c1a6809f034e297a04fc05d002a297a03dc0951ffe001c11980411ff64f2c03d8fd901d60a3c7ee83a311da3eca03dc18102ca05d4024881703ba01ec132872880f705d40c0816900530494014405b8012004c02b80210082145c0d6881709da)) (q (ReplayFast.packedGroup 6 0x2c620f912921c502ae02b805307fa37cc017918304461d243a78fc91fd643bc6c180b11969014e2f28052813f100c9d840538156014c6b38f170956015a029c0dd0156015c1fe8d7d0066027c89d8fe108b20b6402940dd80ae0dec1fe845b0ae208241119135001617da02ec37b00ba43d2069c5df1b0102be20f8e2e8157015c0558f170bbe31ac78d82cb1e12134422d80e30f7e539c09f901d1c7102ae05580af019b177c2e68f6705963daa057c09f00ae023c1fe92e505621a3422d837b083e134406640ab80ae02ac79f83ed04ca392a055c09f00ae02ac057845b06f6023c97282b10d1a074c20f80cd8ae2484a063c73306a61caa055c0ab00ad00962c1802481570fd401d80250b06029e01d83f521c6009487e8878813f179405380570156085406380a700ae4a1c3a487b9013e318c063c0a700ae374c78483f503f9029e2f280a7012a015c030939a818b177c78d40a780ae01840538d26818301846e940bf988223a2027c41b009d02de8e48514816b13ac09a837500ee45c4987818c8163044c08784770bea3942053c033014d02b608980ac801f3cfc0078e42815b4b64131407789d61abc03b40ab9bbe00ec053c5f71bd902960fe8dec8147116c268868d0905027e8718f3e80c30ff40fe405f8daa1cc202bc05700c2017c9f38eb080cb313c86783f30c3d017e030805700be17ac7cb406180ae0194758803700c24f2474083f300ce00147478c8b01e60b2c2018d4d005a4944752812b09d60f94879809f00f7109c212838080c3019402b8eb11b6e3a0403094531a99019603d8057000a017c7ce8cef1a1a3d5c79784eb00ca019c09990c907ca36340168a910bb24b4c1c48f9b083613f4201924109363a2423186a703320e02032ce0500ca363454890f7083645c44ee823728a1027e9b19240812b07ac040c0e3158901ee02b807b00be3e1479783f301024cbc6c64081800a3d5c03ec08f285901ee02b807b00be3e146c68e050066142203dc05700be01960028f5705964fa2030c0051d1e0b2c9e4405f8bca015e7b88f751d36015c78c805f00ca01848648d7f00663a6c016813309d633b498289dd042615c403d840306a2054472682c7210a1e043a187b1221a3b841c3844908a61bcc5e9407b9e8204e484b91ea80cb13ac7b88e9b1bde08542e68f7300ca02446bf875b118a106c06a845308aa04bca1b405f9d363dc47b2807b00be3c646bf802d223e1ed43d687b70e723f243a38bf7221a075406a936f13ba084c2b88223210a2f8c163813f203a393202fc07d00be3dca03ece9b05963d040f58825011e1d643de84a10a36450c88183c5079600fc18f407b9e323dc474d8c631bdd019616591851e81018e23f91c5091101862e68f7280bf173474d405d8ebe20aa02dc6f301c60d0202bce9b1ee2177c7b7405587c600bc943924d0406042c2d18e5d2649011e0238e7c80a74d4422f8e4a808f3ab47794043800a351a01ac0051cf500a610d8114804f537478c40098012175c376801c8013009c376800719ee0022013c6ed0afe20f40044021989e3aaa00fc2c911d100760798008803700bc9a240138fce1b1a008c0a7015600a474e4009a9ea0044004801b0d6e077c01b8013000e00740f580a1000a018c1d58ac50ec239da00ec0110012006c35b801c8037004400380130036007c0ef80370142027c00281eb25ee018a00fc0070466086c01b881709da07c200dc011006e004c004800701c6006c0ef801d03d62b14023401d83be001c04f401b81c6015c02140118026001c004904f0022006c071801d0d3e1adc358812f2942007c30992d7032e4e0c225848f21a2309c305401f850a0e3a00ec0090026004400d8007209e008200dc01b003a07ac3c18ee30201007681581ce8037144c2cd905b20ae40cc03d4011802600440f5801e8023004400d812f0026038ca5080090d621adc34f83e3000e413c00e81811ffe0a144e7919d25ae184c8ed8315276a323414780351cee014c0134035939e038c29b8041004f13fca02401d8022006c097801301c6528400486b107c6001c8278fdb091e1234059801d003e144c9078ac5233a10ea00dc12f0026038ca5080090d621a7c323919d25ae184c9da80c71dc6006a00fc007014e009c0558f791be2537474e401b8c8e004c0048007006a144c03e81b30b2e007c0cb801b22f900d6358865a8023004c0048007002206040ba817b00aa015c02d81eb006a0c44827805c80b73ffc003805500b6144c5628565062a092c29c405ba0a60c44003904f00b60c5481d805d8ce6029c02f405b8a2e10a49c5909880af05ec0ba826f188e01841b794e3017101563d7850300a9004600980070012413c07180430022015631586bd0f06196c77181e90a263fcc9554043825a086c350805b094500a62eb8f788037101c3b08ac480270024003801b0d6e004c01b81df0142176402a40138036002435886b70d3e001c1198091209e010c014801301360a148ce86130a1a0172009c013071d00a6358802900ad010e00d80090d621adc34f8091000e0204289804301360a148ce861327061434101806480870024048801b0102144c003904f071e010c03e40818d6e012c09786b10d3e001c82780570f5e0c4404d82852002020409192d7270607ec2408e3d04063a74a068db880af) (q (ReplayFast.packedGroup 6 0x4e470e404f805a0dec22d8b290e7e1eb4027838680b739f4047805325ca0ac2029d0c91d32107c34680a3014e1f6c745807d0f620bdc74e401fa6fe36c200dc05b00ae007c006805300c2006c69184d718560fbc07984090f9a3f244ea929d0cbe366c04b875c80370184029801f001a03cc01b801b00ee45c431786af06ea13ac39788c7026a024404180b50312030c16782d10246196421286eb22ae469c5f290228037014c02d8057003e003400d8d4b1cfe00aca06928f04061f3c0a2812d2751006e269801b1a8a00ac01981f92442513c70c406180b60034030805300ae016c006809a80a7015c02d801f001a00dc038805326fd01c602b800d006e007c02d805300c300146d8405381e6014c27583750d5e1cbc46380bf00ee45c4030862f026a038c0c3835f00e23bac0678fca80e34c7c330947f11a501868b8800508360fbc92c8e7a80a701840298e7f00e217cc70c407181e6046c63540538bba006c0294061800a0fbc73d8f051d19016e006801f006e015c02d8db31a9200ac1ba8c7b012209bc03086af09d602d4041812302521cbc879916280c339f474c877708b6134420f82030fba1a0c970405b801a007c01b80571b660dd473e80710d5e13ac09a80770e5e020402d82031c8e018419c405b817e39f40288e9d00b63f2a05fc3c507a218a2040d171083629b474540719cfa3a64107841f08b60dec94380db0e921d3c60e8feb0b0e21e200fc00d00ae007c03880811cf9026e1078005017e351a040cdaf1a8a083c05f40719cfa001473d85dd1d060b2c63540538b96032a00fc053001a015c00f8005013636c49b880811a4601c4056d2271b3501c60028db118560d4200fc057001a0ff46d9820f005e00dc02984eb00964a1c00f874b1c3a04740388d49012232ca038cdb3041e4a1c3a4807100a23a7416594691d4101c63dc90e31d15014e00680570182014c02580710b961774065937d041e02b2065cea705963aaa056c45b09a602b2060c057001a014c04d8db52982348a04dc20f28190206165848680e3001402583831b623a34017839280a70dec0258e991b66116c089802f041e0ff44528074801b015c029800d00e23cec040930500ae014c00680711e76020423b809b0d2a38fa04dc09b1e7502060408f1d000a3c4406085d90bd63ce479982cb0122020a060d171026a13ac3578f1d000a3c44677846725ce0b3c8ab85d90bd63ce47998b13019502063cf8f1d1bb20fbc06f8d6f031623a2038c5e500a601c400680571e4202049828e390562084c16f40718bca01c2041c13509d61abc1ba818901861cbc1af815880e3015c00680c0803f4aec3a489e6801b007c04180d300ae0fbc0068d970c7a2082006c05300e204cc1f2806700ae007c04180d301c2001467783ef09d6176400680eb005a2a449698389083613f4093924121a63a2424d84630a1a03bc73381d5241e0e02006c1332222080c98284770446003404d8e4881df2e7434b81470442237473240eb82664444101930508ee088c04d800d1a7901c602b8053003e020c06980711b2e384c01984c9251d01c6048800509d603ac0388477026a1abc1ba8ec70e5e06340c4835f06a20a5a038c00501d60fbc077802d00e2313426b9205028e0d446d340ef9a5a0844a0640eb9af2379c54890f7083645c423b821128a103861f780e1280204cc98284772222080c2f582230136003473040e98bd63642070d401012202d423b85eb1b22382c01680718066084403890b10e920904a3940d38106007c029805701a6432404a8005281e379a069d0c90bd6503c705408b88424902041c5e5003d01868b182cb263d007e02b801f1efe014c030813301063944982822305624444101800c8107007c02980571efe0184040c3e508ce18a404d40619be600bc0308e51040e051c1fe808b00e101866f983fd254204fc03084771a2245c2030ccf3206a00ec1a88f44806307ac562401f8102014c02b80311b0e00cc1fe801f1bee0f9409b82b122763f8422c82c52916427200fc215003e231409f814701aa407472a403180a6020c040805700c20f94099930500fe0ac4101809b01a600c42e682df1ca500c6019802d02660ff427590f30062088c04486970eae07540a283870712106c27e924109361a9c9c990bc81a70b7c69b409b82660f9427584671da50266292856280c3015c1fe805309d6020c040809100c2349c61f8c3b005a17346fa90f3025e32cc0a2838708362fac24d90d31d121a9c34d90bd0c26026c8ca80990186062422089350f8a4372041c08100a6015c0418d8702ae3dea041c4eb01060ff407080d3005a00cc89d882108b21d5c8f4924081c3349c0ab8df0810713ac0358215005e01c4048874d0e860edc99d875b14fe50e46c040818106014c02b81eb00c202048648ddf01fa438c6cf87c1023a119c3af91c323b1020e02b83fd00a643242ef81fd1be1014e02b805301060382073c38b11d1038678e8f2701c21a3c6b740e19e3a037e00280dd9e2202ae2f58f3305964c02041c05300ae020c7b480ab1b1200b426b9205240604fc0a380d5203a396a055c0051e9e17647c882cb04f100060008fe28107015c04183ef0c4249d2041c05700a60ff40558083272a360a041c08f25ca0ac409580790406088c1328e5102220b1c04187d71969) (ReplayFast.packedGroup 6 0x3b147bc8097837a3f2a041c083021e48cc049c0011ca5020e04182b1042a01cc3a880970b9a020c158837509d2394c10a80e3025a061c09f907d01260d0204bc73908da022e16290de81070854089868d00e61d3c7f585cd2466394c22e8489083e3c7a040d233279d01fe2e68080801f0054274840507ee1b5c007807f19de3da43d58275270211841eb84331e3a426c0b083990b760f7c1e592fb108a3724a0c407f801e005403f808306ea446435780cc81070ac400a800f00fe446c041808b0ea2279c71c408b801e005403f82b101061ce400a911b0115020e1658215002a446c041810d00a2393a041c215250e1d247e287510e720b2c00a911b1d8a3d9c04b8e4e80ff020c1ba91190d5e01fa041c0990105026e280891881070ac410a808300e5026688d83d706d5020e3a48fc50ea21ce410a911b01063cfc72180978f5604fc07a400f802a446c00782cb012e39449608f1c812f08549a580c48117214c86f400fa236003c7a2932b1ca1003e88d8215001e0dd488c86832362390c22e810f00e61d3c7f585770912106c071812d276e2a92007c21508ea446c158836b0116390c03987510e72003c111898a811711d488d836b042a020e36b84e907f241cc039813f0e9203c435440819efa46c47a3407f9ed23a6479f83f9014901f601b8f7f1e9246c46fb4077a1161ae2038c21117dd01860ae81750d520f7412740158036339400a40278bb217ac7064015803600540138061006e03cc6d98c2b00e2157c6da40719b6e116c26b8daf00e218746cd407181c630ac07990ff027e053c0a687bf03da2b146d84061802a006c003807100c2005400d8071004e001c81080e309ae10243e687b90bb2438c0188de880e3009c00a801b187637dc61f855f1bde37b407180711b3e539c0188dde80e3038c268845b187e30ec87f813f029e05343df81ed158a377a013c0150036001c0138db300bf36e42e88dbc804f005402f8531002a017c00d80072042181c013806109ae10243e781450d5613ac0979409212a4832013c01500be006c003802700c3176470340278036005402f80070bb237fc59a8027028e36a202fc0150036016e0038df50ba637c2027c0052785010e2ec8f12802b006c2bf8015107a010c027803709d611e4003805f00a9013e00a801b000e15fc41e804300b6013c2ec8f3d19aa157a027c01b000e013c1f980570bb23e7a02dc0150036010c00380470036013c02d84eb00bf0fcc112405b800e3e642e88f9e80af13ac112404f80360fbc26b940d0812080c3e794950d6e1aac9854043802a006c0038043009e015c7598e8126823a9202bc057000a025473d405781c600bc1f7800524a200c4746404f8086005400d8007009e3acc2e88eae809f010c00a801b000e013c02ace830ba23a1a027c3ef000e008401792510ba23a9a021c0150036001c021804f00023cc2027c02f0bb2313c7c34043802a006c0038043009e1764071800500623c4a027c007008f176429e4043a81e0052013d0ff027e17642f58b351f19005600d8007002a028401b4015800e009c7508e9b008e3a643558c7b01e6341400a9188804f013c02184eb0d563b1c02a8027044e13ac1f186ab1fca3b1c2bf94dd10d638e4285810b026a14fc564405589d60f8c3558fe5000e3dcc78f8cf71ca6142c08586368087010c000c22707fe15cc10382ff12d21d5c0004043800e0254021404f800e013c27586ab1d8e015c013822709d60f8c3558fe50ba6393c78d91a50eae1d2c0a2805480af0f8c78f8cf72642080c00a9418809f001c0278027000e013c02b94dd1e2d015e113826518ca0ac41b5821115924d2c71c404f9ed63dcc78f841f09a2288c1328e5280873d1c7b58f731e3e00bc058403f83ca07b4466805f20ba02643094021805e008201cce351be1006e02b800d0036009401c90c91aa23a7c26b9205027e051c9508e2480733aa401c8d511d3e134c1f78e850c7610240168e250f9e480c0a280d521d24b4a01cc08f1d3e3aa4742841f04ca389401c811125ca11da01cc4d308b649840019132804b006c006803700ae009474f8dbb1d0a135c1f78881281a106c8b88dc8804b006c00680571d3e3aa46dd83ef1e0a3a1200dc057001a00dc00d804f007200fc0128e7f020635141f784090f9a3f2494e89d527a63862012c04f004a00fc021804f07de4a341f7802d0bba0dec3e7814525a6106c02d84eb0115016e6408c7d0375010e6a584d7181a0dec1f784090f9e0d449ec8d30807f4f7c01ecd4524ea1f3c3e687d10efe3f243a1812b253a275470c813f242a40749b283c901aa0b1403f910d04063a8a012c04f004a010c0028e8d09ae48140a381391c35009601a83ef265e0fbc6a3803d1f86009201ec0a71a8d00e602b800d0036013c04792e52192012c01e807d27ca0e5434690c9083e01c42ee84a500061f5c1328fc50072388a01ed0c9007a3a3476d82651c3d00f601b804b0d1a134c22d90c9011e0fbc07991430256038c02d83c5079601e41d6844b2282106c2fd8017007e00f425290db119a0a643eb81830f9204fc3e285cb096210bc74a405b811e04ac0718ef500f1013e02d8d491cfa018402793051d31018673e805b1a9200b402580711d3200cc1bd8c7b00c20d442c68e1c80e3116c34680ae80c33a2c05883ed1d32)))) (q (q (ReplayFast.packedGroup 6 0x8e2f18002803f1bb4919812328fe1b9c7718267061a1b2a00ad13d1e89000e00a801f0006023c8648037004601048038f8907ce0eac01b85e52801008e00283f31e2a3d4c627861f24d5005600a8039003f000c00a801f004600dc00380270bb23852013c037000e009c96a846109ce4c2c2ec8f3d0b661d6a013c0370bb23e5464b8f3c8047008c001801f0afe20f40038015004e00fc02f803114ce0152018c02107e217447418f051d4d00860108e86804f00146d88e7b07e600bc533804e80470054001801f0afe20f40038023007e00c4013403f808210040dc84e900b500c60118041002a10040dc8003003e15fc41e800701c600c41d58fcb158a1e447ee84390866079401f8fbc8063176402383f3005e299c2f592511f19008e0018005003e001c9d38003002a007c00383f30bb20014789802f24a2299c7a8401f802a00c401b84e901e6038c0018059025a0dd4a19818702a605540028071003e3aa474986af017e3bac88c813a803f001400f80e309d204b41ba818702aa054ca1980f300c21004775839501e6038c0119387042d01c607184e9025a0dd40c3813f00e22cd4742407188ea038c274812d06ea061c0aa8153027e50cc079807108020284775876726f501c60028b351cf5016601880f3006e005491980e30006012c02c80711b763a147548c951c4a00141f98461025e0434749924d08021d343a592470f621f3c87b84090836114c228938b01722aac775931e80e3016400a8031000600dc002801f041e01840208401037203cc0118e7f08c2491c2ee80971d05008e1f98041080206e427480f301c617743ad87371072172c20d845109fa114c065940919a246b4230812f0d361a9c1e59247271602e405986131dd64c7c01184fb0d9a0e645614061800a3a341eb93c680b300c400180591b76325c7424059806200540019233117601646d78d9b083e02f202cc04b041e01cc3a78feb09ba4d2c23f8e188063000c00280310bca0162018c0030062005403085e509d20dd4a19807101c604b40c38155106e054c2008eeb00fe1abc88c937680ff13a4a1980e3030e055441b815308023bac13c4071800a01c2030c0150062000c030847501c613a40968375030e05540a9813f286620dc0408401014201fa040c005166a3c42018c0310006018400280599ec217ac7d182cb254500c60408059002a000c0308cef0bd60014071807100821004018910303724ddc7c5909b0f55020600182bd0006018400280812526379a040c00504224d2c06e405980060af402c8003000a00540308cef00e24a4c00280710156038c0188211008210040dc9233250e1d247e485eb26ee3e2c73087ab025e043409f816921361c24110928080ff3bac3b3937680e33d3c1eb85d91ebd01862f2800280b3000c15e847507d2000c071801500fe0444040803126ee11d42748061043e179403880588103000c0028ab50bca3c449a58de680ff48cc94885e51b4e4d2c71f405989ba2bc2001c00319ca000c00a805921923db47bf808f246604ac72a92e505621afca77807d8222283a02cc015000600e6274808f200e038c0958c1b078a0f24471818d030a491c1bb909b2261000e00a8003007200dc274805925aa0f8c3558fe50562001c750822b0b5d016673e80591d31016e1d58fcb01263f7202ccdb30106424a01fc5250aae016201cc003002a01f46fb80390216027423091888073005403e8df70006029400a807d1bee000c01c8401008213a461f8c3b01c6016c1d58fcb158a1e447ee843908660e9c2ab803f0d4a031a01ccded1ba6377c0038df507fe30e461e92330072367c29d8fd508ba107c1bd87570eb21f640a291fb0f7a12241c2842d254900e66ef8007007237d203ec003002a0204085807d25aa1184158918900fd01f60408003002a02747b6810f00f90276632809c81431004071818702a63bac98f80b90c5e3122040c003002a020405280070141029623085528103000c003808100023e02040c08118ca000a049c4390866149429588cd04aa1c02040c0150562000c003808100023c7a040c211010200bc03a87510e72001c42b934b1ed5020691980070125016646686db0879003e00380588007005400780371b6613a4001810b01063a64230808d05620dd435780bf0e5e491c3698080811b04342564083821e12b2001c015001e00dc6d98e9f0006020c2308ea1006e02342009247080231ec07985c7012e3a72046c20f1d1600dc2748e7d005e01b448c807508361d246688fc90f7202342f884a081073a841ff8e9f0ade3a649198e1d283639f2031c68d06fa11748fd87350f761f5c03140039b663a7c04180031d321eac09f8db31d3e41d474540039b663a7c001808385963a747628e7c8007446c70e845d1b6613a4745808306ea0fe401d80e3025a061c09f80f700064582041ce8b07f20df488d8e1d1d3e0f0c158400f802a003c0418df6813b48cc1b540839be64e7c6f9939d01050266346845d05d5020e6f9939f2466367c6ef83f900760f5c3168dec80ff043403ed2331ca9003e0078f7f0b9a3e0403e82cb0bbe3dea007c00f00fe00047be408186ea48cc137833280ff00540078083042a01fc2e68f6b22e2106c04e407f856201fc086808080ff01fc04185cd08023dac230924719ee010420081b91e3e) (ReplayFast.packedGroup 6 0x176400d4015a28a0052010c23d048e319c877401f823a119c09191c9003e0b5c203860506a10076697802f0152362a00dc0210036005400e803e8037006c010401d98a2007200dc01b08c2005400e83e525aa18a44338d50804300540118d510076005400e80051a8e008c6a8801b181a03cc01a93c4803700546a5801b1aa200ec1f9801d002a003c1bd926b166a1f3c09f87d9028a485c15991fb1a61006e00a8d4b0042006c6a64023a9ea007200dc015000e006c6a94021802a352c00a80051a8e100400e83e7001e38b409b80c90216012c07d8d30803b0054691801d1aa2024443380150042352c6a8801110ce0054079878f1aa600f40134021992e003a00ec01d002a348c00a80071aa60fc400780571889007600a8d4b000e354c1f8800f1e0a348a00dc4c3001d0056007801d002a006c01b802100763ac401984db24b648143e787d1028e05143a1932d1c490086007801d002a006c01883f3006e36ec6498c8f1d62136c92d88390f9a1f447e487430a32497200ac02101e6139c01184a7001e024401084e7003600dc01684e3002a04bc86692028047006c01b801d10b5006e376801d0042008c00d813307ca13ac07984611b9a211402a8025080204ec923806708c20f94200832911be01ec27b84f50466034486080452765008e376801d0036003c00e8091004203cc011841b007200f613a840d08c213ac20288df0dae1eac9c0803d0d4e01da01ec40d22361b5c20291190e560ddc317908b098100e6969855b20f6042c0294023804202440798023004f1eac0a984eb07ee1b5c9c0840519a204bc1e58c8301ca4fba011c021003a504c012869b0d4e13ac0798cd10796238c011813a804b001401e4023a35a1434309401d804254240128021001e0074003802307c613ac35580571fca02b46db4025804a003c0108461026637348c4841b07e600dc96987b128e10096010800f25aa012c23083e3000e334409792330836462401b85d51b7a389c086907a8043011c012802100763aa2012c047001e001474680211d5217742e58ea71d56149c01c8014804353d40108037001e530401285e11d5100960108037000e1754755402387e20fbc7594021804a003c00383f300460082012c00f005a0094013800f012213a40278375025a0624020818c809f012c007802d009e3aa46dd81130151013e91980912516012c2e580210dae087c20084e907d203cc42685dd009e162c29383f7049e44e488985bd0b76057c82f8433211650741734021804236f202ac3e5026622a46e684e708c2019c20288df06fe00d41de401587e64814958801521f5014e1f9802d0f6205143e8929f1965011ea60800e808304fc06a92b0804708ac0198089243200cc01692830112005622993a50ead003e6a28023000e3a1401d8023000e3a1400a8e7f001e03cc2f08504806b0f9403383490af6100c0998dcd09ce22a42a2837f086609d2011c00f002a39fc63595091d09003e0118035002a39fc0038e851b5e00c42f08037223638641ca84e708c243b421986d701e643cc02087570e96235c0078053220d008e7438daf00463a141c88daf002a39fc6388c6d0a76144c11688e9040652b40238036807b00f474a4053821a012a027c2ab2782435a023c3f3005612e2020d0f30a4e1184273840311be4e0406883f3186a43ec110813f11ba0114862857d08664fda01fc03b1aa1005600a8d44807b172c7494015806a433c3e7874b00660fcc3e68fc9007e001c0208e85010e04fc01e8e81002a149c2574015800e0054742404181ce36ba01fc3f30066433c3e68fc90aa100963768024802b00cc1f99379219e1f347e48015011100ee2f0801a8073178409f9139006d00c62f08024803f0b5c33e8068802b021c110813f0a3d004e0ea944480231bb400d400f826a118445484e7080a237c351400980264692001c009002a001c00186ed012a0042004c00f002a001c0018031002a000c004800f1cfa3a2c00a80071d4208ac01d83f919ca36cc04487570eb21d2c3de9287249a443c101801f011a3a74961855d1d3100c600285d51d29009e1f9804e801f000c2f68003002a009c86485d7001d009e00185ed002a33940018009000e48cc0138ded1bbe37d46cf8fd508ba0b52013c01519ca0004007401f821e044c70e85f50561005600a8031011e432400f80271d0a3aa4972847704ca186c7124031802a000c00f80271b763a1464a802f000a0fcc74984e3189e10243d48ea90f9e080c1a8812f0e9605149d48e2506024932013c0150bc2000a011c78f1d0d007e00a85ed0005005600f808f25ca007c00a8e9f00060ac42e485db1d423a741658e8b00760fe48648e991cfa014c74d84ad0222018c2c08098803f005473e8db31d3e000c071801f0b92176c7508e9d05963a2c01380231d31009e017841f09be02c451184be8047083c943874d0f6226fc7d5401f81c6005473e8db3005e3a7c00186ed0562083c3438023003e387408680750e92026c3dc85c91d3a3a841658e8b07f200ec871806d254a3a6c20d91c50892139c08f9412804739f43768e990c62137c919935f1c39005600a80231e3a023c00192e520b217a47bb82cb1e8a023c09590c91ed21bb415886bf0d12029c7b8923300fa394200ac003004637cc78e802f20b217a47bb82cb0029)) (q (ReplayFast.packedGroup 6 0x1d0c46c81d50062087c0d8917b031e474c06540058016009c05e802502ae00740248091005a00cc1048223001a13f400281d5009a1a5c3a087450e7e024c0a287871f92447c126808501360d8409f812f2829001605e8571004a088c1048049012200c4060821f000a309451e812f0f3608bc1a782e2806300b4096826f140a0c5420d80d521b1003605e822307121eb42f18fc9001a02cc4128085007600be09f93dc800b03041bd809b083e447c34687ad0f662cfc7f58093246602d400294968017021c0018071015a00c410a8051008200bc96387491f921d4439c8215230a088c0fe91d3007a0ff400585270112021409f9139006b178c01a4087800602e2037c02b21f2076481e406b86f64792029c22323da437a025c3fd08be2c9c8f240218bc6014a00dc5e3012900562ef805e801f320c8364009a0da1e6c08440018012000420f808b002a00bc0358475019e0ffc001809101a6008408581130182006c88f814518ca13b40684001802a01ac0048475019e0ffc2d68d5500e200ac3ca90ef0eae1d643a587bd00de30c408581132092003c85292a7000231cc70c8963009501c6001808680431f7c89f4015811653d4001800901b60092004c021002a000c0458009005e0ffc115801b11a21a5c06a81d5298a311c06040218006005400480cf0112008403040098006005404580cf00f601dc038813d010e00ac115919b0eb21ef4852807d0142467c039812f06a2142c02e800900e903460158cb281170344035801501c2000c04580ad277a0292045c06b002a033c06984d108b6107c1bd856f1056170c1fd87850f5a1f5c34186850d1a447c65a8035018200c408583750432022c19a40d380c24ef404440d181a2000c06994dd01b60052068c0a101be0092067c0d129ea033a068c0cf00d60054070800301c64ef406840e3814a033c035801501c20ffc1bd856f01ca447c3d6873508ba038a072c0030061038605080d38b9a01fa010c02f044e0ffc01087948027035400940cf81a60004069800307fe028407080cf2126043c07140cf812200c404e83e30196033a071d2330089038605080d301bf51a40524011800e004206ec3db029102de08b80b681b7009c9de80b881a7000c00a80b9004e447c3d6837b07fe48cc05a845d22ed033e015846109ce3ba4659401ba9ba00c200ac01500360274a7a85cd0131006e04d801580060054a7a83e50b5a034c067801b260a030400f85cd0152008e34a805a803743d43ab877f02660f942739233260a030400d885700b5006e019801b00460172067c033014a15bc050837b005a033c03091e502720112067c0a1014a15bc88b82031b9a48cc20d83870f6a4c1439c80c10456033c0ff40d3806203462e680ac800b00141b540cf800a1c32066c00510a5032e0028d048193001460a40c7800a33c2062c0051ef9030e0028cf28183001415840bf800a37d205ec0051be502e60028d26816b00146cf40b3800a37da058c00519f102be0028f76815b00146c140ab800a3d12054c0051ee1029e0028f7e814b001474f40a1800a39f204fc0051d4102760028e98813700146f64099800a3da204bc0051ecd02560028f6c812700146f7408d800a3dd2044c0051afd021e0028d668107001465c4081800a32f203fc0051e3901f60028f0880f7001478b4077800a3c6203ac0051e4101ce0028f1a80e3001465f406d800a3c7a034c0051ee501960028d8480c700147b54061800a3a6a02fc0051c9d01760028e3880b700147284059800a394a02bc0051c95014e0028e54809f001469b4047800a390a022c0051c39010e0028e9c808300146c0403f800a3dba01ec0051ae900ee0028dde8073001479f4037800a35f201ac0051b0d00c60028d48804f00146e94025800a36ca00ec0051be1005600a800301220072011c56f07fe08ac10682c728d6022200ec005025e000c6938033187630fc00e8def1b663f8c11387590f7a42946e98ddf06a2367c22f800900ba37dc2858df2803b001409780031a4e0ffc2738dd3005a36cc659877f003a4b542e68df2803b00149198d9f10ae0ac200dc02d21ea1d5c0a2912d00b9002626c8008802b001400a8f670ba63a6200ac5ad025e006c716893b0ba6005200dc0051be236cc0018d2703b228ec0168dd2802b001474e85c71d3d003e0008e80800b000c018800f002a001400d8f10801f006c00a800f000a001c021401b803a006c00a8d6e803b006c0038015001e17646b8401b802a003c00d94f5004a005400d94f5001e008c79c8ccf107a00747939305006900761f98ef880370054007801b1bb20e2ca64401b802a003c00385d91aaa376c01991872509005601880270036005400e80e88063179400d40278036179400d801d004a009c00a8005003a35e40118d95006200e401b8d968073451c42240378bda006a013c01d0036009400e80150036008c6ca8c1f006201546968091040e1d6c2f6841b004e365a018c01b0bca007400a8d8900ca006a00bc0170de6439c04f83b6804b17b4006401da9ea005400380231a5e007401886b725aa363c1f7802509ae080c534925a806300740038015004634bc00d8d6104220fcc012c015000e015c2c48838803b001c01180151b1634bc017801d268a363a00ec023002a001c6c58d2f246634fc087801c8047) (q (ReplayFast.packedGroup 5 0xac93086830d12133c22680a7254a1b5c055872f0a4e05a489c401180fe107c054801108b6134405386890fb9003e004807f001602640028003015a447c3d6812b00f2080c00780a92466016c97280c1014a044400b400f8012002c04c911f0f5a3f241fe88210149002e004800519de002c004800501524c1406080a50272008a004c015006600240028067003248cc007802700360084060805d02221a3410980cd044600741538017027e01d43ce84e90dae0c245138361049d0086060868d02ae447c015802100bd00ae22e811127fd00863d68fc90042088c4128be3005e011a00dc0c1246600cc03d805702ae025c163801d23d604fc01c85272272006a013cffd00aa24940b193f4801f001400a8013001204ac97c83cb0792006400785e300e9006600a8009000a03cc0059233008a028404e845d223e107c00987b301823fac932401581ca01c400180c9001200140058037083e005406082130d1a48cc027845d022212243eb80178446504200ac0e500060014004813125f20f241e58035001f101436b86a9001e3012005d30500a900260138033002a00ec013800500220dec0048013018208340054013825600b410c93a90f6e1d1c886801317ed00560048005002a01dc050803100b900560028009004e00441bd91170406002e00580610bc60232005c033001600ac010400b8b1a0112004c00b000a009c0088015018200f401f86bf102e13b45f48049075e005c20181190022019c00c90490082102c00480b70796292a020c52701b900fe343868d012900f609c80048077010403b4015807e0012005c027001600f41fe80330ae2005422f91e522760dec0504015802a0112005c03b004e001401f80c1007a0834019800b008302842fb807a801715c4019802d0016177c2fb80968017010c005809c807f046497c92e507924dac0b191088077009c019800502724c14060803b007b01dc01f815700c100ee2b8803b014201ac022403b8d2a0052018d3050d2a0302013c003004d00ae2b882230095009e07280110069006e00d809c804b1df47e4822321be03b45f1401d858e014a005c68d0a021642002c00b000a007403f80a100564b1c3a8873921be1d247e48033044602141a2919b00ee08548e98191236201f40418081000201bc462807301b2035c05d92330a4e1cf43fe805d019a1e242908b1701da04b41378251161100760058005001b00ac00680c3018e0294103913d0446460c3ad88c5269602ac3ca915d0ea2107421180d901ae02641dd819103261ce41a8908504f6016a006c02b0066083c86588c90eb632bc9a587510e9a035420d84fd0e72) (ReplayFast.packedGroup 3 0x8005013e01b400194f5017e001c9398062800f0004002800329ea02fc04f806d01620f8c01480c104221d6c20d8cd10011000e002800100da001400080c50016001c00180050002018c032841f223e1ecc7f5801301821a34051802b00d248cc02c400b800e001400080c507ca432409980050002019404f802d260a030411982230012139c66d923319a2406c02c841b058e0e1c57b80250f5900260028001018201a400f869500b1001e000800500da02fc001800d00c90016003800900160264002807f083e003c04780ad014a447c0168bf50f5a1edc05787b90e8e004c88680c1002248cc02d845d0222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35645 : (runProg 6 (evenMask 217) (s35645,get4 s35645 0) p35645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s35645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4757 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z5872,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7026,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4054,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1380 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,(R Z6471 u88 88),Z2348,Z2348⟩,⟨Z3155,(R (R Z7647 u88 88) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z665,Z4284,Z665,Z665⟩,⟨Z1517,Z5113,Z1517,Z1517⟩,⟨Z2553,Z6661,Z2553,Z2553⟩,⟨Z3274,Z7729,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z823 80),Z4536,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5432,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2754 56),(R Z6859 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3521,(R Z7817 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z4777 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2129 44),Z6022,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2952 57),(R Z7338 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4122,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1398 27),(R Z4902 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R Z6492 u88 88),Z2381,Z2381⟩,⟨Z3193,(R (R Z7665 u88 88) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z703 74),Z4348,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,(R Z5152 u36 36),Z1539,Z1539⟩,⟨Z2619,Z6712,Z2619,Z2619⟩,⟨Z3300,(R (R Z7747 u98 98) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u82 Z914 82),(R Z4588 u36 36),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1812,Z5481,Z1812,Z1812⟩,⟨(R Z2800 u120 120),Z6926,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3613,Z7849,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1208 56),(R Z4801 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2221 u108 108),Z6078,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7360 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4178,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R Z5014 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R Z6546 u98 98),Z2427,Z2427⟩,⟨Z3209,(R Z7687 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u7 Z735 7),Z4428,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u27 Z1560 27),Z5214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2652 56),Z6778,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3352,(R Z7771 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z964 91),Z4652,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R Z5615 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2856 u120 120),(R Z6982 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4010 u8 8) u36 36),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1307,(R Z4836 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z6262 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),Z7392,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z596 80),Z4224,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1501,Z5081,Z1501,Z1501⟩,⟨Z2449,Z6584,Z2449,Z2449⟩,⟨Z3257,(R Z7707 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z807 80),Z4488,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1606,(R Z5376 u36 36),Z1606,Z1606⟩,⟨Z2693,Z6837,Z2693,Z2693⟩,⟨Z3434,Z7795,Z3434,Z3434⟩⟩,⟨⟨(R u82 Z1018 82),Z4700,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1904 101),Z5752,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2873 56),Z7003,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1099 21),(R Z4762 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5968,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2939 121),Z7030,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4084 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),(R Z6475 u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3174,(R (R Z7651 u88 88) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z670,Z4292,Z670,Z670⟩,⟨Z1524,Z5122,Z1524,Z1524⟩,⟨(R Z2567 u18 18),Z6677,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u56 Z3278 56),(R (R Z7733 u98 98) u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u80 Z827 80),Z4548,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5443,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2764 56),Z6871,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3563,Z7836,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3876,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4784 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6054 u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2956 57),(R Z7342 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4142,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1402 27),Z4914,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z6501 u104 104),Z2389,Z2389⟩,⟨Z3197,(R Z7675 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z707,Z4364,Z707,Z707⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨Z2627,Z6725,Z2627,Z2627⟩,⟨Z3309,(R Z7757 u98 98),Z3309,Z3309⟩⟩,⟨⟨(R u82 Z922 82),Z4600,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨Z2804,Z6930,Z2804,Z2804⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z3986 u8 8),Z141,Z141⟩,⟨(R u56 Z1216 56),(R Z4806 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2227 44),Z6088,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7367,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4186,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1461 21),Z5026,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2432,(R Z6556 u98 98),Z2432,Z2432⟩,⟨Z3232,(R Z7692 u98 98),Z3232,Z3232⟩⟩,⟨⟨Z740,Z4452,Z740,Z740⟩,⟨(R u27 Z1571 27),Z5282,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2660 56),(R (R Z6821 u88 88) u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3372,(R Z7775 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z973 91),Z4664,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),Z5661,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2861 56),Z6987,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4020 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1344 82),(R Z4842 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2313 101),(R Z6450 u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),(R (R Z7633 u88 88) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4242,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,Z5089,Z1505,Z1505⟩,⟨(R u80 Z2471 80),Z6600,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3262,(R Z7711 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u80 Z811 80),Z4502,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1630 u16 16),Z5383,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2698 u120 120),(R Z6842 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3447,(R Z7805 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u82 Z1030 82),Z4724,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5772 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2877 56),Z7007,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R Z4767 u8 8),Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z5990 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7034,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z4096,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1389 91),(R Z4876 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,(R Z6482 u88 88),Z2368,Z2368⟩,⟨Z3180,(R Z7656 u88 88),Z3180,Z3180⟩⟩,⟨⟨Z681,Z4312,Z681,Z681⟩,⟨Z1530,(R Z5128 u36 36),Z1530,Z1530⟩,⟨Z2578,Z6693,Z2578,Z2578⟩,⟨(R u56 Z3282 56),(R Z7738 u98 98),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4560 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1787 u36 36),Z5452,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z6878,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3572,Z7840,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4789 u8 8) u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2179 44),(R Z6062 u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2976 121),Z7349,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4152 u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z4957,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,Z6512,Z2404,Z2404⟩,⟨Z3201,(R Z7679 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z711 80),(R Z4384 u36 36),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1548,Z5177,Z1548,Z1548⟩,⟨Z2641,(R Z6767 u88 88),Z2641,Z2641⟩,⟨(R Z3315 u120 120),(R Z7761 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4620,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5540,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u56 Z2813 56),(R Z6973 u88 88),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z3994 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4815 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),Z6094,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u44 Z3069 44),(R Z7374 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z558 91),Z4194,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,Z5040,Z1483,Z1483⟩,⟨(R u44 Z2436 44),(R Z6561 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,(R Z7696 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R u80 Z754 80),Z4470,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1585 91),Z5341,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2676,(R Z6826 u88 88),Z2676,Z2676⟩,⟨Z3378,Z7785,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z982 91),Z4672,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z5677,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2865 56),(R Z6992 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4038 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1352 74),(R (R Z4849 u8 8) u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2322 101),(R (R Z6455 u88 88) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R Z7638 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z628,Z4252,Z628,Z628⟩,⟨Z1509,Z5095,Z1509,Z1509⟩,⟨(R u57 Z2493 57),(R Z6619 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u56 Z3266 56),Z7721,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u80 Z815 80),Z4512,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1642 80),Z5400,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6846 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3465,(R Z7809 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1961 37),Z5789,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2884 56),(R Z7012 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1138 82),(R Z4772 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2112,Z6008,Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R (R Z7333 u88 88) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4104,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),(R Z4888 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,(R Z6486 u88 88),Z2377,Z2377⟩,⟨Z3186,(R (R Z7661 u88 88) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z699 80),Z4328,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1534,Z5136,Z1534,Z1534⟩,⟨(R Z2588 u98 98),Z6700,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3293,(R (R Z7743 u98 98) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z872 65),(R Z4572 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1799,(R Z5467 u36 36),Z1799,Z1799⟩,⟨Z2796,Z6883,Z2796,Z2796⟩,⟨Z3589,Z7845,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3895 u8 8),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,(R Z4797 u8 8),Z1202,Z1202⟩,⟨Z2214,(R Z6069 u104 104),Z2214,Z2214⟩,⟨(R u121 Z2980 121),(R (R Z7354 u98 98) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4160,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1426 91),Z4984,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R (R Z6537 u98 98) u104 104),Z2415,Z2415⟩,⟨Z3205,(R Z7683 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z715 74),Z4416,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1552,Z5191,Z1552,Z1552⟩,⟨Z2646,Z6773,Z2646,Z2646⟩,⟨Z3326,(R Z7766 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z936,Z4640,Z936,Z936⟩,⟨(R u37 Z1879 37),Z5596,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2850,(R Z6978 u88 88),Z2850,Z2850⟩,Z3642⟩⟩,⟨⟨⟨Z186,(R Z4002 u8 8),Z186,Z186⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4826 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z6246 u88 88),Z2276,Z2276⟩,⟨Z3096,Z7384,Z3096,Z3096⟩⟩,⟨⟨(R u44 Z585 44),(R Z4214 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1496,Z5072,Z1496,Z1496⟩,⟨(R u44 Z2441 44),(R Z6568 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,Z7701,Z3246,Z3246⟩⟩,⟨⟨(R Z776 u71 71),Z4478,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1592 91),Z5356,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2683,(R Z6831 u104 104),Z2683,Z2683⟩,⟨Z3385,Z7789,Z3385,Z3385⟩⟩,⟨⟨Z1008,Z4686,Z1008,Z1008⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2869 56),(R Z6998 u98 98),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3743⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4046 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u27 Z1371 27),(R Z4858 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2333,(R (R Z6462 u88 88) u104 104),Z2333,Z2333⟩,⟨(R u121 Z3143 121),(R Z7642 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4268,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1513,Z5104,Z1513,Z1513⟩,⟨(R u121 Z2529 121),(R Z6624 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,Z7725,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z819 80),Z4526,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1654 u88 88),Z5405,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2734 101),Z6853,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3512,(R Z7813 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4753 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5850,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u57 Z2929 57),Z7022,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z4758 u8 8) u36 36),Z1095,Z1095⟩,⟨(R u101 Z1996 101),(R Z5907 u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),Z7027,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u7 Z320 7),Z4060,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u91 Z1381 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),(R Z6472 u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,(R (R Z7648 u88 88) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z666,Z4286,Z666,Z666⟩,⟨Z1518,Z5115,Z1518,Z1518⟩,⟨Z2562,Z6662,Z2562,Z2562⟩,⟨(R u56 Z3275 56),Z7730,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u80 Z824 80),Z4542,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5433 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2755 56),(R Z6860 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3524,Z7833,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4781 u8 8),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2131 44),Z6026,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2953 57),(R Z7339 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4128,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1399 27),(R Z4903 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6494 u98 98),Z2382,Z2382⟩,⟨Z3194,(R (R Z7666 u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u74 Z704 74),Z4352,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1540,(R Z5154 u36 36),Z1540,Z1540⟩,⟨Z2621,(R Z6719 u88 88),Z2621,Z2621⟩,⟨Z3302,(R Z7754 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u82 Z916 82),Z4592,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1813,Z5487,Z1813,Z1813⟩,⟨(R Z2801 u120 120),Z6927,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3614,Z7850,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1210 56),(R Z4802 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7362 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,(R Z5018 u36 36),Z1446,Z1446⟩,⟨Z2429,(R Z6550 u98 98),Z2429,Z2429⟩,⟨Z3210,(R Z7688 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z737,(R Z4432 u36 36),Z737,Z737⟩,⟨(R u27 Z1564 27),Z5215,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2654 56),(R Z6818 u88 88),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3353,(R Z7772 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z967 91),Z4654,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5636,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2857 u120 120),Z6983,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4012 u8 8) u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4838 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u101 Z2307 101),Z6272,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),Z7394,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4226,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1502,Z5082,Z1502,Z1502⟩,⟨(R u44 Z2452 44),Z6588,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3258,(R Z7708 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z808 80),Z4490,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1621,(R Z5377 u36 36),Z1621,Z1621⟩,⟨(R Z2694 u120 120),Z6838,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3441,Z7796,Z3441,Z3441⟩⟩,⟨⟨(R u82 Z1019 82),Z4704,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1939 101),(R Z5761 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2874 56),Z7004,(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1103 21),(R Z4763 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u57 Z2067 57),(R Z5982 u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7031,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4088,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1385 91),(R Z4869 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,(R Z6476 u88 88),Z2356,Z2356⟩,⟨Z3176,(R (R Z7652 u88 88) u104 104),Z3176,Z3176⟩⟩,⟨⟨Z671,Z4296,Z671,Z671⟩,⟨Z1525,Z5124,Z1525,Z1525⟩,⟨Z2568,Z6678,Z2568,Z2568⟩,⟨(R u56 Z3279 56),(R Z7735 u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u80 Z828 80),Z4550,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R Z1737 u38 38),(R Z5444 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2766 56),Z6872,(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3564,Z7837,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4785 u8 8),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2170,(R Z6056 u88 88),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z7343 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4146,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),Z4918,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2390,(R Z6502 u104 104),Z2390,Z2390⟩,⟨Z3198,(R Z7676 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4368,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1545,Z5172,Z1545,Z1545⟩,⟨Z2630,Z6727,Z2630,Z2630⟩,⟨(R Z3311 u120 120),(R Z7758 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u82 Z924 82),Z4604,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1854,Z5519,Z1854,Z1854⟩,⟨(R Z2805 u120 120),Z6931,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3988 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 Z1219 56),(R Z4810 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2229 44),Z6090,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7371 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4188,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1467 21),Z5029,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2433,(R Z6557 u98 98),Z2433,Z2433⟩,⟨Z3233,(R Z7693 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z747 u16 16),Z4460,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),(R Z5317 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2662,(R Z6823 u88 88),Z2662,Z2662⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z977 91),Z4666,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z5665 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2862 56),Z6988,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3670⟩⟩,⟨⟨⟨Z247,(R Z4022 u8 8),Z247,Z247⟩,⟨(R u74 Z1345 74),(R Z4846 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2316 101),(R Z6452 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z7634 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z619,Z4244,Z619,Z619⟩,⟨Z1506,Z5090,Z1506,Z1506⟩,⟨(R u80 Z2477 80),(R Z6606 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3263,Z7718,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z812 80),Z4504,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1631 u16 16),Z5387,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2699 u120 120),(R Z6843 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3449,(R Z7806 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u82 Z1031 82),Z4726,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1958,(R Z5774 u36 36),Z1958,Z1958⟩,⟨(R u56 Z2878 56),Z7008,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1110,(R Z4768 u8 8),Z1110,Z1110⟩,⟨(R u121 Z2102 121),(R Z5992 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),Z7035,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,⟨(R u91 Z1390 91),(R Z4882 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R Z6483 u88 88),Z2371,Z2371⟩,⟨Z3181,(R Z7657 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z691,Z4316,Z691,Z691⟩,⟨Z1531,Z5129,Z1531,Z1531⟩,⟨(R u82 Z2580 82),Z6696,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3283,(R Z7739 u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4564 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1788 u36 36),(R Z5454 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2784,Z6880,Z2784,Z2784⟩,⟨Z3574,Z7841,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4792 u8 8),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2207,(R Z6064 u98 98),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7351,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4154,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z4959,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,Z6530,Z2406,Z2406⟩,⟨Z3202,(R Z7680 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z712 80),Z4394,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1549,Z5180,Z1549,Z1549⟩,⟨Z2642,Z6768,Z2642,Z2642⟩,⟨(R Z3316 u120 120),(R Z7763 u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4624,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5587,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2815 56),(R (R Z6974 u88 88) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3637⟩⟩,⟨⟨⟨Z174,(R Z3996 u8 8),Z174,Z174⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4816 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),Z6096,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3074,(R Z7375 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z560,Z4198,Z560,Z560⟩,⟨Z1489,Z5041,Z1489,Z1489⟩,⟨Z2437,(R Z6562 u98 98),Z2437,Z2437⟩,⟨Z3240,(R Z7697 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u80 Z757 80),Z4472,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1586 91),Z5350,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2677,(R Z6827 u88 88),Z2677,Z2677⟩,⟨Z3380,Z7786,Z3380,Z3380⟩⟩,⟨⟨Z985,Z4676,Z985,Z985⟩,⟨(R u101 Z1896 101),Z5680,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2866 56),(R (R Z6993 u98 98) u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4040 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4852 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2325,(R (R Z6456 u88 88) u98 98),Z2325,Z2325⟩,⟨(R u121 Z3137 121),(R Z7639 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z634,Z4256,Z634,Z634⟩,⟨Z1510,Z5099,Z1510,Z1510⟩,⟨(R u121 Z2516 121),(R Z6620 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,Z7722,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z816 80),(R Z4516 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1644 80),Z5401,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6847 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3508,(R Z7810 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u21 Z1046 21),(R (R Z4741 u8 8) u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5793,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u57 Z2915 57),(R Z7013 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1139 82),(R (R Z4774 u8 8) u36 36),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2117,Z6014,Z2117,Z2117⟩,⟨(R u57 Z2949 57),(R Z7334 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,(R Z4891 u8 8),Z1394,Z1394⟩,⟨Z2378,(R Z6489 u88 88),Z2378,Z2378⟩,⟨Z3187,(R (R Z7662 u88 88) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u80 Z700 80),(R Z4332 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1535,Z5141,Z1535,Z1535⟩,⟨Z2594,Z6701,Z2594,Z2594⟩,⟨Z3294,(R (R Z7744 u98 98) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z910 82),(R Z4578 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1800,(R Z5468 u36 36),Z1800,Z1800⟩,⟨Z2797,(R Z6920 u88 88),Z2797,Z2797⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R Z4798 u8 8),Z1203,Z1203⟩,⟨(R Z2217 u108 108),(R Z6070 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7356 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4162,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z4995,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,(R (R Z6538 u98 98) u104 104),Z2416,Z2416⟩,⟨Z3206,(R Z7684 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z716 74),Z4420,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1554 27),Z5194,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,Z6775,Z2647,Z2647⟩,⟨Z3339,(R Z7767 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5601,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2853 u120 120),(R Z6979 u88 88),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨Z187,(R Z4004 u8 8),Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4827 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6248 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3099 u108 108),Z7385,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4216 u36 36),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R Z1498 u85 85),Z5074,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,(R Z6570 u104 104),Z2443,Z2443⟩,⟨Z3247,Z7702,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z804 80),Z4480,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1596 91),Z5361,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2687,Z6833,Z2687,Z2687⟩,⟨Z3386,Z7790,Z3386,Z3386⟩⟩,⟨⟨(R Z1011 u18 18),Z4688,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2870 56),(R Z6999 u98 98),(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3745⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4048 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u27 Z1377 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,(R (R Z6464 u88 88) u104 104),Z2341,Z2341⟩,⟨(R u121 Z3144 121),(R (R Z7643 u88 88) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4272,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1514,(R Z5105 u36 36),Z1514,Z1514⟩,⟨Z2537,(R Z6626 u104 104),Z2537,Z2537⟩,⟨Z3271,Z7726,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z820 80),Z4528,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5409,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z6855,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3515,(R Z7814 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4754 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5851,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z7023,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1097 21),(R Z4759 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1998 101),Z5954,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),Z7028,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4062,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),(R Z6473 u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,(R (R Z7649 u88 88) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z668,Z4288,Z668,Z668⟩,⟨Z1519,Z5116,Z1519,Z1519⟩,⟨(R Z2563 u18 18),Z6664,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3276,Z7731,Z3276,Z3276⟩⟩,⟨⟨(R u80 Z825 80),Z4544,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5436,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2757 56),(R Z6861 u104 104),(R u56 Z2757 56),(R u56 Z2757 56)⟩,⟨Z3525,Z7834,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1152 21),(R Z4782 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u74 Z2150 74),Z6038,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2954 57),(R Z7340 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4134,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1400 27),Z4906,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2383,(R Z6496 u98 98),Z2383,Z2383⟩,⟨Z3195,(R Z7673 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z705,Z4358,Z705,Z705⟩,⟨Z1541,(R Z5155 u36 36),Z1541,Z1541⟩,⟨Z2623,Z6722,Z2623,Z2623⟩,⟨Z3303,(R Z7755 u98 98),Z3303,Z3303⟩⟩,⟨⟨(R u82 Z918 82),Z4594,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R Z2802 u120 120),Z6928,(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3615,Z7851,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,(R (R Z4803 u8 8) u36 36),Z1212,Z1212⟩,⟨(R u44 Z2224 44),Z6084,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7364,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4182,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z5021,Z1447,Z1447⟩,⟨Z2430,(R Z6552 u98 98),Z2430,Z2430⟩,⟨Z3211,(R (R Z7689 u98 98) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z738 7),Z4446,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u27 Z1565 27),Z5221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,(R (R Z6819 u88 88) u98 98),Z2656,Z2656⟩,⟨Z3357,(R Z7773 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z970 91),Z4656,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),Z5656,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,(R Z6984 u104 104),Z2858,Z2858⟩,Z3663⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4014 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1330 u10 10),(R (R Z4839 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),Z6276,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,Z7395,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4228,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1503,Z5083,Z1503,Z1503⟩,⟨Z2464,Z6590,Z2464,Z2464⟩,⟨Z3259,(R Z7709 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z809 80),Z4492,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1628,(R Z5379 u36 36),Z1628,Z1628⟩,⟨(R Z2695 u120 120),(R Z6839 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3443,(R Z7803 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R u101 Z1940 101),(R Z5765 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2875 56),Z7005,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1104 21),(R Z4765 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2093 121),(R Z5984 u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7032,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4092,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1387 91),(R Z4874 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R Z6478 u88 88),Z2358,Z2358⟩,⟨Z3178,(R Z7654 u88 88),Z3178,Z3178⟩⟩,⟨⟨Z679,Z4304,Z679,Z679⟩,⟨Z1527,Z5125,Z1527,Z1527⟩,⟨(R u82 Z2571 82),Z6680,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3280,(R Z7736 u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u80 Z829 80),Z4552,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u56 Z2768 56),Z6875,(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3566,Z7838,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1167 7),(R Z4787 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 Z2172 44),Z6058,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2974 121),(R Z7345 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4148,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1404 27),Z4945,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R Z6503 u104 104),Z2392,Z2392⟩,⟨Z3199,(R Z7677 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4376,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1546,Z5175,Z1546,Z1546⟩,⟨Z2632,Z6728,Z2632,Z2632⟩,⟨(R Z3312 u120 120),(R Z7759 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u82 Z927 82),Z4612,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5530,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2806,(R Z6971 u88 88),Z2806,Z2806⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3990 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z4811 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),Z6092,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7372 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4190,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1470,Z5033,Z1470,Z1470⟩,⟨Z2434,(R Z6558 u98 98),Z2434,Z2434⟩,⟨Z3234,(R Z7694 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u80 Z751 80),Z4464,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1580 91),Z5333,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 Z2665 56),(R Z6824 u88 88),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3375,Z7783,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z979 91),Z4668,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),(R Z5670 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2863 56),Z6989,(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4024 u8 8),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4847 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u101 Z2317 101),(R (R Z6453 u88 88) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R (R Z7635 u88 88) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨Z1507,Z5091,Z1507,Z1507⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6612 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3264,Z7719,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z813 80),Z4506,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1632 u16 16),Z5390,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2700,(R Z6844 u98 98),Z2700,Z2700⟩,⟨Z3458,(R Z7807 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z1035,Z4728,Z1035,Z1035⟩,⟨(R u37 Z1959 37),(R Z5776 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2879 56),(R Z7010 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R Z4769 u8 8),Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z5998 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,Z7036,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4100,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1391 91),(R Z4886 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,(R Z6484 u88 88),Z2374,Z2374⟩,⟨Z3182,(R Z7658 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4320,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1532,Z5131,Z1532,Z1532⟩,⟨(R u82 Z2582 82),Z6697,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u56 Z3284 56),(R Z7740 u98 98),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4566 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1791,Z5457,Z1791,Z1791⟩,⟨Z2786,Z6881,Z2786,Z2786⟩,⟨Z3575,Z7842,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z4793 u8 8),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨(R u121 Z2978 121),Z7352,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4156,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1424 91),Z4963,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z6532,Z2411,Z2411⟩,⟨Z3203,(R Z7681 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z713 80),Z4398,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1550,Z5184,Z1550,Z1550⟩,⟨Z2644,(R Z6769 u98 98),Z2644,Z2644⟩,⟨Z3317,(R Z7764 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4628,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5588 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2824,(R Z6976 u88 88),Z2824,Z2824⟩,Z3639⟩⟩,⟨⟨⟨Z184,(R Z3998 u8 8),Z184,Z184⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4819 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),Z6098,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3089,(R Z7376 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z565,Z4206,Z565,Z565⟩,⟨(R Z1494 u85 85),Z5065,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,(R Z6564 u98 98),Z2438,Z2438⟩,⟨Z3241,Z7699,Z3241,Z3241⟩⟩,⟨⟨(R u80 Z760 80),(R Z4474 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1590 91),Z5352,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2681,(R Z6828 u88 88),Z2681,Z2681⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩,⟨⟨Z989,Z4682,Z989,Z989⟩,⟨(R u101 Z1897 101),Z5691,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2867 56),(R Z6996 u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4042 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1363 27),(R Z4856 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2329,(R Z6458 u88 88),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R Z7640 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4260,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1511,Z5100,Z1511,Z1511⟩,⟨(R u121 Z2519 121),(R Z6621 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,Z7723,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z817 80),Z4520,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u80 Z1648 80),Z5402,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u101 Z2729 101),(R Z6848 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3509,(R Z7811 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4744 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1969 37),Z5799,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2916 57),(R Z7014 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1140 82),(R Z4775 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2119 44),Z6016,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2950 57),(R (R Z7335 u88 88) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),(R Z4895 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,(R Z6490 u88 88),Z2379,Z2379⟩,⟨Z3188,(R (R Z7663 u88 88) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z701 80),Z4342,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,Z5146,Z1537,Z1537⟩,⟨Z2600,Z6702,Z2600,Z2600⟩,⟨Z3296,(R (R Z7745 u98 98) u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u82 Z911 82),(R Z4580 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1801,(R Z5470 u36 36),Z1801,Z1801⟩,⟨Z2798,Z6923,Z2798,Z2798⟩,⟨Z3598,Z7847,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1205 56),(R Z4799 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2219 u108 108),(R Z6071 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7358 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4164,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z5005,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z6539 u98 98) u104 104),Z2418,Z2418⟩,⟨Z3207,(R Z7685 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z717,Z4422,Z717,Z717⟩,⟨(R u27 Z1558 27),Z5197,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u56 Z2648 56),Z6776,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3341,(R Z7768 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z5602,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2854 u120 120),(R Z6980 u88 88),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4006 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4828 u8 8) u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z6252,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,Z7386,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4218,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R Z1499 u85 85),Z5077,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2446 44),(R Z6572 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3251,Z7704,Z3251,Z3251⟩⟩,⟨⟨(R u80 Z805 80),Z4484,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u91 Z1597 91),Z5366,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,Z6834,Z2688,Z2688⟩,⟨Z3388,Z7793,Z3388,Z3388⟩⟩,⟨⟨(R Z1013 u18 18),Z4690,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1902 101),Z5750,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2871 56),(R Z7000 u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3746⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4050,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1378 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,(R Z6469 u88 88),Z2342,Z2342⟩,⟨(R u121 Z3149 121),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4276 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1515,Z5108,Z1515,Z1515⟩,⟨Z2541,(R Z6628 u104 104),Z2541,Z2541⟩,⟨(R u56 Z3272 56),Z7727,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u80 Z821 80),Z4530,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5424,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z6857 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3517,(R Z7815 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4755 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5852,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u121 Z2931 121),Z7024,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1098 21),(R Z4761 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5966,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2937 121),Z7029,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4080,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1383 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),(R Z6474 u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3173,(R (R Z7650 u88 88) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z669,Z4290,Z669,Z669⟩,⟨Z1520,(R Z5117 u36 36),Z1520,Z1520⟩,⟨(R Z2564 u18 18),Z6665,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3277,Z7732,Z3277,Z3277⟩⟩,⟨⟨(R u80 Z826 80),Z4546,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5441,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2758,(R Z6862 u104 104),Z2758,Z2758⟩,⟨Z3550,Z7835,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1158 7),(R Z4783 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u74 Z2162 74),Z6040,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2955 57),(R Z7341 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4140,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),(R Z4911 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6500,Z2388,Z2388⟩,⟨Z3196,(R Z7674 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z706,Z4360,Z706,Z706⟩,⟨Z1543,Z5165,Z1543,Z1543⟩,⟨Z2626,(R Z6723 u104 104),Z2626,Z2626⟩,⟨Z3306,(R Z7756 u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u82 Z920 82),Z4596,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R Z2803 u120 120),Z6929,(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3616,Z7852,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3982 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u56 Z1214 56),(R Z4805 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2226 44),Z6086,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7366,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),Z5022,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2431,(R Z6554 u98 98),Z2431,Z2431⟩,⟨Z3219,(R Z7691 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u7 Z739 7),Z4448,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u27 Z1570 27),Z5224,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u56 Z2658 56),(R Z6820 u88 88),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3359,(R Z7774 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z971 91),Z4662,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),Z5657,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2860 56),Z6986,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4016 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4840 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2311 101),Z6280,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7396,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4230,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1504,Z5085,Z1504,Z1504⟩,⟨(R u80 Z2465 80),Z6598,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3260,(R Z7710 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z810 80),Z4496,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1629 u16 16),Z5382,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2696 u120 120),(R (R Z6840 u98 98) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3446,(R Z7804 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u82 Z1029 82),Z4722,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1941 101),(R Z5771 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2876 56),Z7006,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1105 21),(R Z4766 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2096 121),Z5988,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z7033,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z390 80),Z4094,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u91 Z1388 91),(R Z4875 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R Z6481 u88 88),Z2367,Z2367⟩,⟨Z3179,(R Z7655 u88 88),Z3179,Z3179⟩⟩,⟨⟨Z680,Z4308,Z680,Z680⟩,⟨Z1528,Z5127,Z1528,Z1528⟩,⟨(R u82 Z2574 82),Z6690,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3281 56),(R Z7737 u98 98),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z830,(R Z4556 u36 36),Z830,Z830⟩,⟨(R Z1786 u36 36),Z5451,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2771,Z6876,Z2771,Z2771⟩,⟨Z3570,Z7839,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4788 u8 8),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z6060,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),Z7347,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4150 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),Z4954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R Z6504 u104 104),Z2401,Z2401⟩,⟨Z3200,(R Z7678 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4380,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1547,Z5176,Z1547,Z1547⟩,⟨Z2639,Z6729,Z2639,Z2639⟩,⟨(R Z3314 u120 120),(R Z7760 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4616,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5535,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2811 56),(R (R Z6972 u88 88) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3992 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1254,(R Z4814 u8 8),Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z6093,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3052,(R Z7373 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z557 91),Z4192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1476,Z5039,Z1476,Z1476⟩,⟨Z2435,(R Z6560 u98 98),Z2435,Z2435⟩,⟨Z3236,(R Z7695 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z753 80),Z4468,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1584 91),Z5340,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2675,(R Z6825 u88 88),Z2675,Z2675⟩,⟨Z3376,Z7784,Z3376,Z3376⟩⟩,⟨⟨(R u91 Z980 91),Z4670,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z5675,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2864 56),Z6991,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3690⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4026 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4848 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u101 Z2320 101),(R (R Z6454 u88 88) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7637 u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨Z1508,(R Z5092 u36 36),Z1508,Z1508⟩,⟨(R u57 Z2490 57),(R Z6618 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,Z7720,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z814 80),Z4508,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u80 Z1635 80),Z5394,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2703 37),(R Z6845 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3463,(R Z7808 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z1040 u88 88),Z4730,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1960 37),(R Z5780 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2881 56),(R Z7011 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z4770 u8 8),Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z6006,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),(R Z7332 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4102,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1392 91),(R Z4887 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,(R Z6485 u88 88),Z2376,Z2376⟩,⟨Z3184,(R Z7659 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4324,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1533,Z5135,Z1533,Z1533⟩,⟨(R u82 Z2585 82),Z6699,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3291,(R (R Z7742 u98 98) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4568 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1797,Z5462,Z1797,Z1797⟩,⟨Z2788,Z6882,Z2788,Z2788⟩,⟨Z3579,Z7843,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4796 u8 8),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨(R u121 Z2979 121),(R Z7353 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4158,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1425 91),Z4972,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,(R Z6536 u98 98),Z2414,Z2414⟩,⟨Z3204,(R Z7682 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u74 Z714 74),Z4412,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1551,Z5190,Z1551,Z1551⟩,⟨Z2645,(R Z6771 u104 104),Z2645,Z2645⟩,⟨Z3322,(R Z7765 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4632,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5591,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2849,(R Z6977 u88 88),Z2849,Z2849⟩,Z3641⟩⟩,⟨⟨⟨Z185,(R Z4000 u8 8),Z185,Z185⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4824 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z6100,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3093,Z7383,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z574 44),Z4210,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1495 u85 85),Z5066,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2440 44),(R Z6566 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,Z7700,Z3245,Z3245⟩⟩,⟨⟨Z766,(R Z4476 u36 36),Z766,Z766⟩,⟨(R u91 Z1591 91),Z5354,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2682,Z6830,Z2682,Z2682⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨Z995,Z4684,Z995,Z995⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2868 56),(R Z6997 u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3742⟩⟩,⟨⟨⟨Z287,(R Z4044 u8 8),Z287,Z287⟩,⟨(R u27 Z1368 27),(R Z4857 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2330,(R Z6460 u88 88),Z2330,Z2330⟩,⟨(R u121 Z3142 121),(R Z7641 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4264,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨(R u121 Z2525 121),(R Z6622 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3269 56),Z7724,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u80 Z818 80),Z4524,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u80 Z1651 80),Z5403,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2732 101),Z6852,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3510,(R Z7812 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1055 21),(R Z4752 u8 8),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1970 37),Z5820,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2923 57),(R Z7015 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4776 u8 8),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),Z6018,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2951 57),(R Z7337 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),(R Z4901 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,(R Z6491 u88 88),Z2380,Z2380⟩,⟨Z3192,(R (R Z7664 u88 88) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z702 74),Z4346,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1538,(R Z5148 u36 36),Z1538,Z1538⟩,⟨Z2616,Z6704,Z2616,Z2616⟩,⟨Z3297,(R (R Z7746 u98 98) u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z913 82),(R Z4584 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1811,Z5478,Z1811,Z1811⟩,⟨Z2799,(R Z6924 u104 104),Z2799,Z2799⟩,⟨Z3602,Z7848,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3927,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,(R Z4800 u8 8),Z1206,Z1206⟩,⟨(R Z2220 u108 108),(R Z6072 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2998,(R Z7359 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z531 27),Z4166,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R Z5013 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R (R Z6540 u98 98) u104 104),Z2420,Z2420⟩,⟨Z3208,(R Z7686 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z724,Z4424,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5199,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,Z6777,Z2651,Z2651⟩,⟨Z3351,(R Z7770 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z954 27),Z4650,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),Z5606,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2855 u120 120),(R Z6981 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4008 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4831 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6254 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z7387,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z593 74),Z4222,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1500,(R Z5078 u36 36),Z1500,Z1500⟩,⟨(R u44 Z2447 44),Z6580,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3252,(R Z7706 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u80 Z806 80),Z4486,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1598 91),Z5371,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2689,Z6836,Z2689,Z2689⟩,⟨Z3390,Z7794,Z3390,Z3390⟩⟩,⟨⟨Z1014,Z4692,Z1014,Z1014⟩,⟨(R u101 Z1903 101),Z5751,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2872 56),(R Z7001 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3749⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4052,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1379 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,(R Z6470 u88 88),Z2345,Z2345⟩,⟨(R u121 Z3150 121),(R (R Z7646 u88 88) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z647,Z4280,Z647,Z647⟩,⟨Z1516,Z5112,Z1516,Z1516⟩,⟨Z2552,Z6656,Z2552,Z2552⟩,⟨(R u56 Z3273 56),Z7728,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u80 Z822 80),Z4532,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5431,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,(R Z6858 u104 104),Z2753,Z2753⟩,⟨Z3519,(R Z7816 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4756 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5854,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u121 Z2932 121),Z7025,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35645 ok35645)
