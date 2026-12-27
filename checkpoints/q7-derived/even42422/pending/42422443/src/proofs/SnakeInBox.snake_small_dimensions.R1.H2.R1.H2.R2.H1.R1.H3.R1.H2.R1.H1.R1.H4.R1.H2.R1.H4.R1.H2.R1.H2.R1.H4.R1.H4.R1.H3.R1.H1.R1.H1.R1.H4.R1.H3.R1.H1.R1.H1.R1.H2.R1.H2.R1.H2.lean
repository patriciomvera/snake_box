import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482970668) (lf 57349) (lf 57349)) (node (lf 15906218125) (lf 9298276008120105762874) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631447) (lf 8781641045777941495816) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980598971) (lf 999907975236288582) (lf 16980598971) (lf 16980598971))) (node (node (lf 7379454317793767399556) (lf 963857191340261406) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466519) (lf 1112518859728715788) (lf 1466519) (lf 1466519)) (node (lf 1144036915530023070) (lf 8781641047976964751372) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293455)) (node (node (lf 85232590957988797898440714) (lf 1080969473886257176) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228341791) (lf 1071955128343183392) (lf 4228341791) (lf 4228341791)) (node (lf 1080990369708572840) (lf 129752707727386) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3391829)) (node (node (lf 864779649745649816) (lf 9297996769550045495326) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 13490512069) (lf 8117197971152999383048) (lf 13490512069) (lf 13490512069)) (node (lf 132507124990128) (lf 1062934183045595162) (lf 132507124990128) (lf 132507124990128)) (lf 107215269789760))) (node (node (node (lf 1204359) (lf 900827140743299136) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 98415686901772) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 1071933684510212108) (lf 6376104027) (lf 6376104027)) (node (lf 16980599005) (lf 122054381387856) (lf 16980599005) (lf 16980599005))) (node (node (lf 1215988393071165446) (lf 131953476108340) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3825541145) (lf 130853897093134) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 1048590) (lf 15504023779) (lf 15504023779)) (lf 3195173)) (node (node (lf 10537361549) (lf 8412471988117571960860) (lf 10537361549) (lf 10537361549)) (node (lf 70922862534705) (lf 135802840023108) (lf 70922862534705) (lf 70922862534705)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987)) (lf 3408231)) (node (node (lf 10773348927599370633250) (lf 9298275998224501112872) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1695939) (lf 87970057289736) (lf 1695939) (lf 1695939)) (node (lf 2056403) (lf 8707755003485306273824) (lf 2056403) (lf 2056403)) (lf 131954482806808))) (node (node (node (lf 13221601413) (lf 1117009268907638868) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607913) (lf 1112496869227397128) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 6493974566855176880140) (lf 14698569883) (lf 14698569883)) (lf 70927023841401)) (node (node (lf 2080579607) (lf 5829873772398985314328) (lf 2080579607) (lf 2080579607)) (node (lf 2056379) (lf 14764703795) (lf 2056379) (lf 2056379)) (node (lf 15906676933) (lf 1062946276330831886) (lf 15906676933) (lf 15906676933)) (lf 3408183)) (node (node (lf 52231030431759) (lf 8486313007608072929308) (lf 52231030431759) (lf 52231030431759)) (node (lf 1614019) (lf 1071965574978715718) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 14764703824) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 3825541129) (lf 9298185928430976794668) (lf 3825541129) (lf 3825541129)) (node (lf 16040845519) (lf 6493974564656153624584) (lf 16040845519) (lf 16040845519)) (node (lf 16712114405) (lf 1071944680835235872) (lf 16712114405) (lf 16712114405)) (lf 1135014318951071772))) (node (node (node (lf 9740061028098481635332) (lf 139654084452478) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 12013633548) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 8707745985290935238668) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 88520954929289) (lf 1080950782188306456) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953428125) (lf 1112511164086730778) (lf 12953428125) (lf 12953428125)) (node (lf 15504023721) (lf 8590589966) (lf 15504023721) (lf 15504023721)) (lf 3293509)) (node (node (lf 2214846489) (lf 6862945487022662680606) (lf 2214846489) (lf 2214846489)) (node (lf 56630687899719) (lf 120958292590684) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735759) (lf 792718202181648410) (lf 140203907735759) (lf 140203907735759)) (lf 3416479)) (node (node (lf 128655344107682) (lf 9150422829054728552500) (lf 128655344107682) (lf 128655344107682)) (node (lf 121510330785989) (lf 8191237149027105013768) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023639) (lf 8117459212916736180292) (lf 2023639) (lf 2023639)) (lf 878307491728326696)))) (node (node (node (node (lf 155655) (lf 954870335063883822) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 9371972920119112007752) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711868617) (lf 8781713103371979554824) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 8707854103567829532742) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 1134993977180651550) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 417806) (lf 1368215) (lf 1368215)) (node (lf 8657821789) (lf 999876091680899084) (lf 8657821789) (lf 8657821789)) (lf 3375385)) (node (node (lf 981886983952629915) (lf 1135039057694261272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575611) (lf 135800424497184) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 108862389141536) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 1335331) (lf 9298275992726942973982) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 630578723212591112) (lf 13490512009) (lf 13490512009)) (node (lf 1007715) (lf 8117360113933724549152) (lf 1007715) (lf 1007715)) (lf 16107724944))) (node (node (node (lf 1597587) (lf 1035935129564659776) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879528) (lf 1112466082901360648) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255168603) (lf 96766418878476) (lf 8255168603) (lf 8255168603)) (node (lf 16980484317) (lf 8781650099156684619868) (lf 16980484317) (lf 16980484317))) (node (node (lf 97316510998665) (lf 1135009370343440442) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 11811577904) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520133) (lf 882793492458504206) (lf 59930162520133) (lf 59930162520133)) (lf 3457321)) (node (node (lf 121506840682637) (lf 7822194192156302082076) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575601) (lf 999906881429028932) (lf 12953575601) (lf 12953575601)) (node (lf 1941613) (lf 13153992772) (lf 1941613) (lf 1941613)) (lf 3539303)) (node (node (lf 3154452519) (lf 8412553061706957799468) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 9127460872) (lf 1925315) (lf 1925315)) (node (lf 2007157) (lf 999887084515360800) (lf 2007157) (lf 2007157)) (lf 878288799225069596))) (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 8855301943827497320616) (lf 135798813491208) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8389369941) (lf 8191075021639542636556) (lf 8389369941) (lf 8389369941)) (lf 70927023808577)) (node (node (lf 10671562903) (lf 6862891440528599253016) (lf 10671562903) (lf 10671562903)) (node (lf 12953542837) (lf 15838576691) (lf 12953542837) (lf 12953542837)) (node (lf 1892455) (lf 990899676335603726) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 122606352326811) (lf 9297996768450533867548) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 120952453726259) (lf 1613893) (lf 1613893)) (node (lf 9298240007368015970476) (lf 1048656) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3252619)) (node (node (lf 11879653543) (lf 6862999539014284247086) (lf 11879653543) (lf 11879653543)) (node (lf 6107603027) (lf 8191075019440519381000) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 8707746005082144538672) (lf 16980549845) (lf 16980549845)) (lf 878300893987373086))) (node (node (node (lf 9740205152083657170948) (lf 131951597060120) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1387172460663054386) (lf 792710508217499660) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6376054815) (lf 8117459182130410602508) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 10805780617) (lf 1080958478769815576) (lf 10805780617) (lf 10805780617)) (node (lf 16980025517) (lf 882803943993278496) (lf 16980025517) (lf 16980025517)) (node (lf 16711999657) (lf 120954869743630) (lf 16711999657) (lf 16711999657)) (lf 3375433)) (node (node (lf 4362346525) (lf 8412490003615593103390) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 122054381387827) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773452463) (lf 8707745992987516633114) (lf 140203773452463) (lf 140203773452463)) (lf 3359103)) (node (node (lf 7315267629) (lf 9150611980239078457396) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206597) (lf 891787498379329544) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693419988264583224) (lf 891820486949388356) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1035935127954047016)))) (node (node (node (node (lf 286739) (lf 1026927929504596020) (lf 286739) (lf 286739)) (node (lf 11142328850567662002214) (lf 9298276015816687157320) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711852185) (lf 720652908340822028) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019293) (lf 999907977518104646) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 9887652997285959254020) (lf 900814493138354220) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515577) (lf 135800423710734) (lf 1515577) (lf 1515577)) (node (lf 8657821729) (lf 10737680398) (lf 8657821729) (lf 8657821729)) (lf 3162395)) (node (node (lf 18143888236557) (lf 7895918118056491204636) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1112496871911751728) (lf 12819325103) (lf 12819325103)) (node (lf 7449960547) (lf 129753110380576) (lf 7449960547) (lf 7449960547)) (lf 3539291)) (node (node (lf 6778331171) (lf 7379508369780556333096) (lf 6778331171) (lf 6778331171)) (node (lf 13490495625) (lf 882780298318823432) (lf 13490495625) (lf 13490495625)) (node (lf 111830139851395718072385586) (lf 882793493264105504) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 878287699444989976))) (node (node (node (lf 872488965) (lf 1144021520621748288) (lf 872488965) (lf 872488965)) (node (lf 106114751783057) (lf 9127223304) (lf 106114751783057) (lf 106114751783057)) (node (lf 104576584825608357357961242) (lf 120955675049996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 8781713150650979549278) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 96766755176584) (lf 1144024266179592264) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711688377) (lf 13154803780) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 1062937480237678606) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 18144022454287) (lf 6641611578635998052380) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526433) (lf 135802840416324) (lf 12953526433) (lf 12953526433)) (node (lf 1639370194860933164) (lf 130855037943876) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244397)) (node (node (lf 11745419427) (lf 9150485875051465343020) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 130851011411976) (lf 15906480325) (lf 15906480325)) (node (lf 8121131061) (lf 8707854082677108604960) (lf 8121131061) (lf 8121131061)) (lf 878300893853155356))) (node (node (node (lf 10134560903) (lf 1117018065000661092) (lf 10134560903) (lf 10134560903)) (node (lf 8855301943827363070096) (lf 999873890375589896) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103053766813) (lf 7231916387398939181068) (lf 139103053766813) (lf 139103053766813)) (lf 8658067521)) (node (node (lf 14429708439) (lf 1080949682676662296) (lf 14429708439) (lf 14429708439)) (node (lf 12550840477) (lf 1466496) (lf 12550840477) (lf 12550840477)) (node (lf 15504007367) (lf 107760730013710) (lf 15504007367) (lf 15504007367)) (lf 3506491)) (node (node (lf 999887088878043286) (lf 8486529180390187106332) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11953940565910645915652) (lf 130853897093200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324327) (lf 14764998748) (lf 69826438324327) (lf 69826438324327)) (lf 3449251)) (node (node (lf 11879653513) (lf 9371846805035894243374) (lf 11879653513) (lf 11879653513)) (node (lf 14430150867) (lf 7231916385199915925512) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8707755012281399296048) (lf 16443416757) (lf 16443416757)) (lf 131954482855966))) (node (node (node (lf 92919001391241) (lf 954848892573876252) (lf 92919001391241) (lf 92919001391241)) (node (lf 93696104730989123072213014) (lf 891811141905858572) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612375) (lf 891789700623810572) (lf 140202699612375) (lf 140202699612375)) (lf 3195149)) (node (node (lf 1269787) (lf 7379535382582227583000) (lf 1269787) (lf 1269787)) (node (lf 1135012671697354924) (lf 98417028759584) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16711983305) (lf 129750962896910) (lf 16711983305) (lf 16711983305)) (lf 3195211)) (node (node (lf 106113677910169) (lf 9371720695450234617886) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466154191170060422) (lf 630578715562180616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 891797397205205018) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13087408139)) (node (node (lf 11879686285) (lf 8412616119798322495546) (lf 11879686285) (lf 11879686285)) (node (lf 12618104422856248672278) (lf 891787501600555016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523849851) (lf 8191345268403510935620) (lf 8523849851) (lf 8523849851)) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 1144021519816441908) (lf 1106053) (lf 1106053)) (node (lf 131404458762415) (lf 9298276022413756923988) (lf 131404458762415) (lf 131404458762415)) (node (lf 136353804877976) (lf 76971182768140) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020102025499227619420) (lf 1062970465587003472) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 918820095555379332) (lf 1116987275252531244) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639541) (lf 120958292295694) (lf 8120639541) (lf 8120639541)) (node (lf 8657707041) (lf 655374) (lf 8657707041) (lf 8657707041)) (lf 3359007)) (node (node (lf 1279072873855819802) (lf 6420223628153316507676) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 17114325167) (lf 98418102501424) (lf 17114325167) (lf 17114325167)) (node (lf 15906726115) (lf 108863462883376) (lf 15906726115) (lf 15906726115)) (lf 3514795)) (node (node (lf 6778429481) (lf 9371846801737359360040) (lf 6778429481) (lf 6778429481)) (node (lf 1695949) (lf 999873890375286792) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 8781532972581023940640) (lf 2007251) (lf 2007251)) (lf 878304192119652376))) (node (node (node (lf 4630618117) (lf 1144024269602144328) (lf 4630618117) (lf 4630618117)) (node (lf 106114751766673) (lf 720650710592782344) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853147) (lf 9396289548) (lf 14832853147) (lf 14832853147)) (lf 1148555360443678910)) (node (node (lf 10403111059) (lf 131956697333860) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357364863026) (lf 655411) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15906676963) (lf 891809487940616206) (lf 15906676963) (lf 15906676963)) (lf 3424565)) (node (node (lf 52229017165839) (lf 6862999529118679597084) (lf 52229017165839) (lf 52229017165839)) (node (lf 1597507) (lf 990900777659367494) (lf 1597507) (lf 1597507)) (node (lf 139104396091621) (lf 122059079008326) (lf 139104396091621) (lf 139104396091621)) (lf 3211631)) (node (node (lf 3288670247) (lf 9150539918246993887276) (lf 3288670247) (lf 3288670247)) (node (lf 15906480269) (lf 693629114774667272) (lf 15906480269) (lf 15906480269)) (node (lf 7852564565) (lf 8781650066171335786528) (lf 7852564565) (lf 7852564565)) (lf 954870333855924252))) (node (node (node (lf 13356032135) (lf 1135033563021803622) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 1112519958971924488) (lf 417827) (lf 417827)) (node (lf 1135028616763703452) (lf 7305793435686459179020) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3227907)) (node (node (lf 1261025489527685128) (lf 6862900447727854010392) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16980074653) (lf 135800021450778) (lf 16980074653) (lf 16980074653)) (node (lf 131407143297191) (lf 1071965570347876366) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 9298194926834138529820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 1062970465587003443) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1648386740300103726) (lf 15838740588) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3187075)) (node (node (lf 15772115117) (lf 7379535397975390371892) (lf 15772115117) (lf 15772115117)) (node (lf 1531287651155091538) (lf 8191147077034557440008) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 974935) (lf 8191345257408394657840) (lf 974935) (lf 974935)) (lf 774711499381112872))) (node (node (node (lf 7379382255801213173892) (lf 1144000076923781148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515671) (lf 990890333708189708) (lf 1515671) (lf 1515671)) (node (lf 140202699514015) (lf 1071933684510752780) (lf 140202699514015) (lf 140202699514015)) (lf 3162383)) (node (node (lf 50031738724379) (lf 8486340027006813945880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1135012671294636188) (lf 1062937480237834272) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16174882985) (lf 107762474844186) (lf 16174882985) (lf 16174882985)) (lf 3211601)) (node (node (lf 106113677893777) (lf 9150395795362336374814) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 1071941381092147226) (lf 16175194349) (lf 16175194349)) (lf 107213659177000)) (node (node (lf 15906218125) (lf 8486529196882861523002) (lf 15906218125) (lf 15906218125)) (node (lf 14967038151) (lf 1071931485487497224) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 999906878006476868) (lf 8523833403) (lf 8523833403)) (lf 900827139401121836))))) (node (node (node (node (node (lf 155653) (lf 1116999921515298860) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 1080973874617188416) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 990866693402886152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816747) (lf 1062958370958999622) (lf 17114816747) (lf 17114816747))) (node (node (lf 106507) (lf 1026907586123563038) (lf 106507) (lf 106507)) (node (lf 1564839) (lf 1071955127001006092) (lf 1564839) (lf 1564839)) (node (lf 1144036915261587614) (lf 990868892426141708) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326223)) (node (node (lf 120409073885339) (lf 1080973871932833816) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 1071944680231256096) (lf 8523341883) (lf 8523341883)) (node (lf 1117019166727536808) (lf 10335813658) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490133)) (node (node (lf 864779649745649808) (lf 1080969474288910366) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512069) (lf 8190984947447971807240) (lf 13490512069) (lf 13490512069)) (node (lf 1007733) (lf 7231916398394055458848) (lf 1007733) (lf 1007733)) (lf 109964250185800))) (node (node (node (lf 1335431) (lf 954870336271843392) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 630578718045208584) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869907) (lf 76974403993612) (lf 6241869907) (lf 6241869907)) (node (lf 139104664527069) (lf 129750962896976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1215997189164187654) (lf 1026922979286351930) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8120639529) (lf 12013535246) (lf 8120639529) (lf 8120639529)) (node (lf 15772475619) (lf 882790193923571726) (lf 15772475619) (lf 15772475619)) (lf 3227941)) (node (node (lf 121506572230797) (lf 8486258964412544385052) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862469153) (lf 990899682174271556) (lf 70922862469153) (lf 70922862469153)) (node (lf 1958123) (lf 130853695766576) (lf 1958123) (lf 1958123)) (lf 3424615)) (node (node (lf 10773348923201055637508) (lf 9372080988917983051816) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1794255) (lf 96766150443016) (lf 1794255) (lf 1794255)) (node (lf 2056371) (lf 8781541979780278698016) (lf 2056371) (lf 2056371)) (lf 1116999920173121560))) (node (node (node (lf 1105927) (lf 1135023667417153620) (lf 1105927) (lf 1105927)) (node (lf 132503030800529) (lf 891787497708085256) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 7231844329804901122060) (lf 16846119067) (lf 16846119067)) (lf 8658083965)) (node (node (lf 5838675991) (lf 6198808653873847435288) (lf 5838675991) (lf 5838675991)) (node (lf 16845856923) (lf 14765416540) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 1071953475719790606) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 86441664369572614550798358) (lf 9150395794262824747036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 1112519963132674118) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167116) (lf 14898937936) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359091)) (node (node (lf 31339370061833) (lf 9371972904725949218860) (lf 31339370061833) (lf 31339370061833)) (node (lf 130856783569094) (lf 7305631303900850290696) (lf 130856783569094) (lf 130856783569094)) (node (lf 16712114389) (lf 7305793455477668479024) (lf 16712114389) (lf 16712114389)) (lf 1144021518205829148))) (node (node (node (lf 9740205143286557491204) (lf 1135043458626453624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466515) (lf 720652909616037900) (lf 1466515) (lf 1466515)) (node (lf 8523604059) (lf 8781532961585907662860) (lf 8523604059) (lf 8523604059)) (lf 3547567)) (node (node (lf 10805780631) (lf 9150296712871999160344) (lf 10805780631) (lf 10805780631)) (node (lf 16980123821) (lf 1062947928685772826) (lf 16980123821) (lf 16980123821)) (node (lf 16712081639) (lf 999920069864292366) (lf 16712081639) (lf 16712081639)) (lf 3342661)) (node (node (lf 4362346527) (lf 8486258965512056012830) (lf 4362346527) (lf 4362346527)) (node (lf 12027736550504451858498) (lf 120954869964892) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140203907735727) (lf 882790194729222170) (lf 140203907735727) (lf 140203907735727)) (lf 3441021)) (node (node (lf 128655344124066) (lf 9297996781644673400884) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832804037) (lf 8707745983091911983112) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 8191246189211708604484) (lf 2039929) (lf 2039929)) (lf 900827139132686376)))) (node (node (node (node (lf 286727) (lf 878304193998700596) (lf 286727) (lf 286727)) (node (lf 61026184060943) (lf 9371981927318366765128) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430052505) (lf 1062924287440945160) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 8781641079862801956934) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1206980094170578948) (lf 1144001176435408926) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 1466382) (lf 2023591) (lf 2023591)) (node (lf 6376103969) (lf 8781713105571002810380) (lf 6376103969) (lf 6376103969)) (lf 3408153)) (node (node (lf 981886983818403986) (lf 9298275989428408090648) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575599) (lf 882802288551682096) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 10738073632) (lf 7449976939) (lf 7449976939)) (lf 3473751)) (node (node (lf 1368227) (lf 8412490009113151242280) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 9126920200) (lf 13490512009) (lf 13490512009)) (node (lf 1007699) (lf 8191147090228696973344) (lf 1007699) (lf 1007699)) (lf 136352529252472))) (node (node (node (lf 1597603) (lf 131954483134528) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430828) (lf 74770213355528) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376087579) (lf 107761535320076) (lf 6376087579) (lf 6376087579)) (node (lf 1139548161054703836) (lf 999920072146010204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 97317584773261) (lf 131954281414720) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711622837) (lf 12013928496) (lf 16711622837) (lf 16711622837)) (node (lf 7315693667) (lf 891800691847462926) (lf 7315693667) (lf 7315693667)) (lf 3440943)) (node (node (lf 14832378013) (lf 9150359765465805717532) (lf 14832378013) (lf 14832378013)) (node (lf 12953575585) (lf 999906877402497092) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478821) (lf 120959433146436) (lf 68726792478821) (lf 68726792478821)) (lf 3441003)) (node (node (lf 6912548903) (lf 9371783753541599313964) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 120955406614536) (lf 1925339) (lf 1925339)) (node (lf 8389599349) (lf 1062937480238071840) (lf 8389599349) (lf 8389599349)) (lf 878294296783290396))) (node (node (node (lf 1543626759) (lf 1135024766928781398) (lf 1543626759) (lf 1543626759)) (node (lf 8855234388183685070992) (lf 990866690986631176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241820701) (lf 8707583855704349605900) (lf 6241820701) (lf 6241820701)) (lf 8658083905)) (node (node (lf 14429659287) (lf 7822122132363240767512) (lf 14429659287) (lf 14429659287)) (node (lf 12953542829) (lf 15839158380) (lf 12953542829) (lf 12953542829)) (node (lf 13208400242012121219110) (lf 999906875724562446) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359035)) (node (node (lf 122606352326807) (lf 1080973872201269276) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042054213) (lf 120958292295760) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298226494919463764140) (lf 122060555403356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375481)) (node (node (lf 11342766217) (lf 9150395804158429397038) (lf 11342766217) (lf 11342766217)) (node (lf 5704933395) (lf 8707583853505326350344) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 8781532981377116962864) (lf 16980549813) (lf 16980549813)) (lf 954870333990141982))) (node (node (node (lf 84122371432583) (lf 711654512695427100) (lf 84122371432583) (lf 84122371432583)) (node (lf 134152768102578) (lf 882803942651101196) (lf 134152768102578) (lf 134152768102578)) (node (lf 8523603999) (lf 8191246158425383026700) (lf 8523603999) (lf 8523603999)) (lf 3227913)) (node (node (lf 12416458905) (lf 6862972505321892069400) (lf 12416458905) (lf 12416458905)) (node (lf 16980025501) (lf 882793495881351200) (lf 16980025501) (lf 16980025501)) (node (lf 16712081637) (lf 1062971565098647566) (lf 16712081637) (lf 16712081637)) (lf 3408201)) (node (node (lf 4362346521) (lf 1080958479172468766) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 135804585246814) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203773255855) (lf 8781532969282489057306) (lf 140203773255855) (lf 140203773255855)) (lf 3383707)) (node (node (lf 59926672416781) (lf 9298185932829023305780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364932) (lf 8117459179931387346952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2040053) (lf 990899676335702084) (lf 2040053) (lf 2040053)) (lf 131954482937896)))) (node (node (node (node (lf 548883) (lf 131954483036212) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (node (lf 16711753881) (lf 792710503452491788) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492573) (lf 1062958372301406278) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 95118293082253) (lf 954857688666898476) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362543157) (lf 107764152565774) (lf 4362543157) (lf 4362543157)) (node (lf 8657805393) (lf 11811553294) (lf 8657805393) (lf 8657805393)) (lf 3195163)) (node (node (lf 51129505521691) (lf 8486213928416270598172) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325087) (lf 891811144321777712) (lf 12819325087) (lf 12819325087)) (node (lf 8255299691) (lf 130852622024736) (lf 8255299691) (lf 8255299691)) (lf 3318163)) (node (node (lf 6778363939) (lf 8412553059507934543912) (lf 6778363939) (lf 6778363939)) (node (lf 1646729) (lf 891787497707782152) (lf 1646729) (lf 1646729)) (node (lf 2023669) (lf 8117450185926272122912) (lf 2023669) (lf 2023669)) (lf 878288798956634136))) (node (node (node (lf 73733) (lf 131954818703432) (lf 73733) (lf 73733)) (node (lf 132504104607919) (lf 12013600776) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 122055186694156) (lf 14967087323) (lf 14967087323)) (node (lf 140204578824415) (lf 1062971566440939614) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 96767761850508) (lf 1026937272937513044) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416524441) (lf 16577495108) (lf 12416524441) (lf 12416524441)) (node (lf 7315693637) (lf 1071944679626637326) (lf 7315693637) (lf 7315693637)) (lf 3326257)) (node (node (lf 52229017165851) (lf 7895990175650529263644) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953460897) (lf 108863664291910) (lf 12953460897) (lf 12953460897)) (node (lf 1639378441399517228) (lf 13154385988) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3309933)) (node (node (lf 15503581351) (lf 9298059827641410191404) (lf 15503581351) (lf 15503581351)) (node (lf 13758931085) (lf 9127854088) (lf 13758931085) (lf 13758931085)) (node (lf 8389566565) (lf 8781641058972081029152) (lf 8389566565) (lf 8389566565)) (lf 878304192388087836))) (node (node (node (lf 11208302727) (lf 1135032463510175844) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 999897532694511624) (lf 1466419) (lf 1466419)) (node (lf 139103053717661) (lf 7305703363693911605260) (lf 139103053717661) (lf 139103053717661)) (lf 8658034753)) (node (node (lf 7895918115861830975622) (lf 9150287705672744402968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980074677) (lf 2023552) (lf 16980074677) (lf 16980074677)) (node (lf 16040911047) (lf 990900775847247886) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 9150611967044938924060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 999920069864292403) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 129757271130206) (lf 61030076833839) (lf 61030076833839)) (lf 3473785)) (node (node (lf 12416524425) (lf 9298185929530488422446) (lf 12416524425) (lf 12416524425)) (node (lf 14698586323) (lf 7305703361494888349704) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 8781541988576371720240) (lf 991351) (lf 991351)) (lf 1116999920575774750))) (node (node (node (lf 110511187435657) (lf 1026906486611935260) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515699) (lf 1112497969007476748) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 990868890010124300) (lf 140202699612319) (lf 140202699612319)) (lf 3244301)) (node (node (lf 17044376608787) (lf 7822257240352062128152) (lf 17044376608787) (lf 17044376608787)) (node (lf 1135012671697354908) (lf 135800424103968) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16711983273) (lf 130850474541070) (lf 16711983273) (lf 16711983273)) (lf 3293515)) (node (node (lf 106113677910161) (lf 6641611579735509680158) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486466157489704943750) (lf 76974940848136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762365821102) (lf 990876586591518746) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 107212987154443)) (node (node (lf 15906250925) (lf 1080973874214535226) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248573974) (lf 990866690986868744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 8707854102468317904964) (lf 8389615707) (lf 8389615707)) (lf 878300894926897196)))) (node (node (node (node (lf 1204357) (lf 131954483085370) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 9298276031209849946212) (lf 16040452263) (lf 16040452263)) (node (lf 136353804779672) (lf 990868890009583628) (lf 136353804779672) (lf 136353804779672)) (node (lf 14020088513050675347548) (lf 1071977664975962192) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 918828891648401540) (lf 1135001673762045996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362543145) (lf 135804450734094) (lf 4362543145) (lf 4362543145)) (node (lf 1585337443887579168) (lf 14764703758) (lf 1585337443887579168) (lf 1585337443887579168)) (lf 3408159)) (node (node (lf 88521223397517) (lf 6641584557038233780252) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 891820490371940420) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 11811815472) (lf 16846266603) (lf 16846266603)) (lf 3391845)) (node (node (lf 6778331141) (lf 9298113868637915480104) (lf 6778331141) (lf 6778331141)) (node (lf 1679555) (lf 1062924286097997832) (lf 1679555) (lf 1679555)) (node (lf 2007219) (lf 882793496485330976) (lf 2007219) (lf 2007219)) (lf 878307490654584856))) (node (node (node (lf 565253) (lf 1026937276360065108) (lf 565253) (lf 565253)) (node (lf 132504104607917) (lf 1112477078017802248) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 7305604284502109274124) (lf 14967070931) (lf 14967070931)) (lf 1148555360443547838)) (node (node (lf 14161240211) (lf 1117018061578109028) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 1466448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789637) (lf 96762392346638) (lf 15369789637) (lf 15369789637)) (lf 3506485)) (node (node (lf 17044242358287) (lf 7822230220953321111580) (lf 17044242358287) (lf 17044242358287)) (node (lf 565315) (lf 1112510067527876678) (lf 565315) (lf 565315)) (node (lf 132507057823917) (lf 129755660517446) (lf 132507057823917) (lf 132507057823917)) (lf 3285391)) (node (node (lf 2751782921) (lf 9298113870836938735660) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097415308) (lf 8117261021547782684680) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852564533) (lf 999887086797176864) (lf 7852564533) (lf 7852564533)) (lf 1026927927893983260))) (node (node (node (lf 891803995751907463) (lf 1144040762276560998) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 417811) (lf 74775381041160) (lf 417811) (lf 417811)) (node (lf 1135028616763637916) (lf 882782498147827724) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3252619)) (node (node (lf 1261038684137005078) (lf 7379409281792660979736) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953493677) (lf 990890334647713818) (lf 12953493677) (lf 12953493677)) (node (lf 9076870067985174806694) (lf 108860241657870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)) (node (node (lf 1318945) (lf 9298275991627431346204) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1062970466325332060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1648386740300070958) (lf 15972958318) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3219847)) (node (node (lf 102266259734690) (lf 7896044232040197341236) (lf 102266259734690) (lf 102266259734690)) (node (lf 1531287651155091524) (lf 7305793433487435923464) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2040055) (lf 8707854091473201627184) (lf 2040055) (lf 2040055)) (lf 878296496611885096))) (node (node (node (lf 7379454313395251101828) (lf 756691608480841758) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2023609) (lf 999876089398845452) (lf 2023609) (lf 2023609)) (node (lf 1144036915530088654) (lf 76974404534284) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211535)) (node (node (lf 50029859659795) (lf 1080966175351324696) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362592315) (lf 1062937480976498720) (lf 4362592315) (lf 4362592315)) (node (lf 16711753897) (lf 108861986488346) (lf 16711753897) (lf 16711753897)) (lf 3244369)) (node (node (lf 106113677861009) (lf 9297969747952281223198) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120453641) (lf 7231754255613330292744) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107185) (lf 84670985928730) (lf 132507192107185) (lf 132507192107185)) (lf 94567664214060)) (node (node (lf 11879686285) (lf 9150611983537613340730) (lf 11879686285) (lf 11879686285)) (node (lf 14967038103) (lf 74775381278728) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 1062957272789778500) (lf 17114833147) (lf 17114833147)) (lf 954870334929666092))))) (node (node (node (node (node (lf 286725) (lf 1135014320024813612) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 9371900862525073948744) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711868629) (lf 8781650052977196253192) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 108860241739846) (lf 17114816731) (lf 17114816731))) (node (node (lf 122891) (lf 131951999713310) (lf 122891) (lf 122891)) (node (lf 1564823) (lf 98415686975500) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 8707863078881247084556) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391763)) (node (node (lf 837756402579759250) (lf 9371846792941266337816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 87969520574496) (lf 4228243487) (lf 4228243487)) (node (lf 1117024664419893416) (lf 96767761055776) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3359063)) (node (node (lf 864779649745617040) (lf 9371846796239801221150) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 110514274869385) (lf 8707493781512778776584) (lf 110514274869385) (lf 110514274869385)) (node (lf 958563) (lf 7305703374689027883040) (lf 958563) (lf 958563)) (lf 125357412974692))) (node (node (node (lf 1597575) (lf 963877535526600768) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 806221308240166920) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 84671790792716) (lf 6241869851) (lf 6241869851)) (node (lf 16980549869) (lf 130850474541136) (lf 16980549869) (lf 16980549869))) (node (node (lf 1215997190170861578) (lf 131953878761530) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8120639513) (lf 12013748250) (lf 8120639513) (lf 8120639513)) (node (lf 8634112179769926238370) (lf 1062934181702746126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)) (node (node (lf 14832345243) (lf 9297915703657241051164) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705503264) (lf 1112510067393658948) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925347) (lf 11812208688) (lf 1925347) (lf 1925347)) (lf 3457383)) (node (node (lf 10773348927599370584068) (lf 1080962878158569516) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1925327) (lf 107761266884616) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 891800695740088352) (lf 1859763) (lf 1859763)) (lf 1135014318682636312))) (node (node (node (lf 1006706695) (lf 1144030866671910996) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607889) (lf 891811141637423112) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810525) (lf 720652911562194956) (lf 1810525) (lf 1810525)) (lf 70927023841345)) (node (node (lf 2080563219) (lf 6420169582758764707864) (lf 2080563219) (lf 2080563219)) (node (lf 12819325083) (lf 16577691740) (lf 12819325083) (lf 12819325083)) (node (lf 134706081079493) (lf 891820483057057806) (lf 134706081079493) (lf 134706081079493)) (lf 3473719)) (node (node (lf 88521357615255) (lf 9297969746852769595420) (lf 88521357615255) (lf 88521357615255)) (node (lf 1728707) (lf 108863664685126) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 15838576720) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391859)) (node (node (lf 10920724719606218145800) (lf 1144046258291195948) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 22549241928) (lf 720650712538939400) (lf 22549241928) (lf 22549241928)) (node (lf 16712114357) (lf 8117450194722365145136) (lf 16712114357) (lf 16712114357)) (lf 878294296917508126))) (node (node (node (lf 9740205152082650513412) (lf 1144050657881211000) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 806232303625043980) (lf 1482805) (lf 1482805)) (node (lf 6376087583) (lf 882782501369053196) (lf 6376087583) (lf 6376087583)) (lf 3383707)) (node (node (lf 10268893321) (lf 9297870665461944008728) (lf 10268893321) (lf 10268893321)) (node (lf 16980123805) (lf 1071955127940530202) (lf 16980123805) (lf 16980123805)) (node (lf 16175128777) (lf 1062970465587003406) (lf 16175128777) (lf 16175128777)) (lf 3162439)) (node (node (lf 35736342732825) (lf 9371702681051725103134) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664485213765386246) (lf 135804451029084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132507191861423) (lf 8117450182627737239578) (lf 132507191861423) (lf 132507191861423)) (lf 3473789)) (node (node (lf 1417261) (lf 1080973873811882036) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 8781532959386884407304) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623476) (lf 8707755023276515573828) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 963877533915988008)))) (node (node (node (node (lf 548871) (lf 878307492533633076) (lf 548871) (lf 548871)) (node (lf 61026049777679) (lf 1135039060915486792) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868569) (lf 1071931486695702536) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 990900778263347270) (lf 2072701) (lf 2072701))) (node (node (lf 1206988890263601156) (lf 131952670801960) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023575) (lf 98416625664014) (lf 2023575) (lf 2023575)) (node (lf 8657821777) (lf 1062926486464200716) (lf 8657821777) (lf 8657821777)) (lf 3490073)) (node (node (lf 981886983952621714) (lf 6641539521041959993372) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575583) (lf 882803945067020336) (lf 12953575583) (lf 12953575583)) (node (lf 7315742819) (lf 120957017227296) (lf 7315742819) (lf 7315742819)) (lf 3490135)) (node (node (lf 1859747) (lf 9371720700947792756776) (lf 1859747) (lf 1859747)) (node (lf 1646789) (lf 693629111150690312) (lf 1646789) (lf 1646789)) (node (lf 1007667) (lf 8707655924293503942688) (lf 1007667) (lf 1007667)) (lf 138551552508028))) (node (node (node (lf 873787397950718084) (lf 1116999922857476160) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1369129474381414440) (lf 98415417606152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6107586587) (lf 108861046964236) (lf 6107586587) (lf 6107586587)) (node (lf 2089087) (lf 8781713149551467921500) (lf 2089087) (lf 2089087))) (node (node (lf 97317584773257) (lf 131954818285640) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953526441) (lf 11812134960) (lf 12953526441) (lf 12953526441)) (node (lf 6778806341) (lf 990879885126008846) (lf 6778806341) (lf 6778806341)) (lf 3178801)) (node (node (lf 14832345229) (lf 9297933718055750565916) (lf 14832345229) (lf 14832345229)) (node (lf 106115691323553) (lf 1112518863486812228) (lf 106115691323553) (lf 106115691323553)) (node (lf 68726792429613) (lf 122058944790596) (lf 68726792429613) (lf 68726792429613)) (lf 3178861)) (node (node (lf 6912598055) (lf 9371810775139363586092) (lf 6912598055) (lf 6912598055)) (node (lf 1053962173398220994) (lf 122054918258696) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8121131109) (lf 87969520812064) (lf 8121131109) (lf 8121131109)) (lf 774704902311346204))) (node (node (node (lf 2617368583) (lf 1144031966183538774) (lf 2617368583) (lf 2617368583)) (node (lf 8855301943827497320592) (lf 990890333439754248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8389369885) (lf 8781370831999322030092) (lf 8389369885) (lf 8389369885)) (lf 8658067577)) (node (node (lf 10671546515) (lf 7895909108658213191704) (lf 10671546515) (lf 10671546515)) (node (lf 12953542813) (lf 15838666860) (lf 12953542813) (lf 12953542813)) (node (lf 13208400238163494748198) (lf 1062957271447273486) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391803)) (node (node (lf 122608365609119) (lf 9371846795140289593372) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953868501719538221060) (lf 120954265763920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007367613317292) (lf 129757136912476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408249)) (node (node (lf 101716705222793) (lf 8412553062806469427246) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107619411) (lf 8781370829800298774536) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 8117459201921619902512) (lf 16443547861) (lf 16443547861)) (lf 963877533244899358))) (node (node (node (lf 84122371432581) (lf 774704907478728732) (lf 84122371432581) (lf 84122371432581)) (node (lf 516153) (lf 1112496869495832588) (lf 516153) (lf 516153)) (node (lf 52232909938719) (lf 8707754992490189996044) (lf 52232909938719) (lf 52232909938719)) (lf 3326217)) (node (node (lf 12416393353) (lf 6862999526919656341528) (lf 12416393353) (lf 12416393353)) (node (lf 16979959965) (lf 1112496870838009888) (lf 16979959965) (lf 16979959965)) (node (lf 16175112393) (lf 1071978764487606286) (lf 16175112393) (lf 16175112393)) (lf 3539273)) (node (node (lf 88521357631633) (lf 9150359766565317345310) (lf 88521357631633) (lf 88521357631633)) (node (lf 7896134315035445444742) (lf 1071986465699643500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762366017742) (lf 882790197950447642) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408255)) (node (node (lf 7315234829) (lf 9150620987438333214772) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 8191246156226359771144) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 1071964470836330564) (lf 2039993) (lf 2039993)) (lf 1116999921246863400)))) (node (node (node (node (lf 548899) (lf 1116999922052169780) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 9150611997831264501844) (lf 12819243183) (lf 12819243183)) (node (lf 136353804878024) (lf 882782497342078988) (lf 136353804878024) (lf 136353804878024)) (node (lf 68727329366109) (lf 1071965571556163654) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 112711552868493) (lf 1026915282704957484) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 108863664209934) (lf 3825639465) (lf 3825639465)) (node (lf 6241787937) (lf 13153894414) (lf 6241787937) (lf 6241787937)) (lf 3277083)) (node (node (lf 51129237069837) (lf 9150296715071022415900) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 891809491229130800) (lf 17114325179) (lf 17114325179)) (node (lf 13355992209000642732130) (lf 10738466848) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3375457)) (node (node (lf 3557138473) (lf 8486340035802906968104) (lf 3557138473) (lf 3557138473)) (node (lf 876611) (lf 74772159512584) (lf 876611) (lf 876611)) (node (lf 2056437) (lf 8191237162221244547104) (lf 2056437) (lf 2056437)) (lf 774702703288090648))) (node (node (node (lf 4630585349) (lf 1117002671837872200) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849681) (lf 693629112828510216) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853203) (lf 129751768203276) (lf 14832853203) (lf 14832853203)) (node (lf 140203773386943) (lf 1071978765695696990) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 96767761850504) (lf 1135023663994601556) (lf 96767761850504) (lf 96767761850504)) (node (lf 1531963) (lf 13288128563) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 87969520418830) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 18144022421519) (lf 8412499009715336232988) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288670369) (lf 990900775847247923) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399468076) (lf 13288210502) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342701)) (node (node (lf 8486285992611741450374) (lf 9371846803936382615596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 7231817306008113594376) (lf 15906611405) (lf 15906611405)) (node (lf 8389566549) (lf 990879887542419488) (lf 8389566549) (lf 8389566549)) (lf 878307490923020316))) (node (node (node (lf 13355786375) (lf 1144039662764933220) (lf 13355786375) (lf 13355786375)) (node (lf 434227) (lf 1112511162878771208) (lf 434227) (lf 434227)) (node (lf 1135028616763703500) (lf 8117360102938608271372) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3162371)) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 12550774941) (lf 882803943590625306) (lf 12550774941) (lf 12550774941)) (node (lf 16040911015) (lf 999907975236206606) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 999903581619609754) (lf 9298185919634883772444) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670172896167502018) (lf 999920075568562268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1648386740300103782) (lf 14899216478) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3506553)) (node (node (lf 828759099802173576) (lf 1144046258425413678) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8043744303020015894674) (lf 792708306576998408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 990888681219424304) (lf 1040503) (lf 1040503)) (lf 1135014319085289502))) (node (node (node (lf 110512261177481) (lf 1116978479159509020) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564857) (lf 98415686582284) (lf 1564857) (lf 1564857)) (node (lf 140202699579599) (lf 999876089399083020) (lf 140202699579599) (lf 140202699579599)) (lf 3293453)) (node (node (lf 32437673631771) (lf 7896044216647034552344) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135012671697289372) (lf 990879885126164512) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16712081609) (lf 87971265249306) (lf 16712081609) (lf 16712081609)) (lf 3342667)) (node (node (lf 88521223381137) (lf 7895990176750040891422) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 999883785980477466) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107212853870620)) (node (node (lf 1417357) (lf 9371846811632964010042) (lf 1417357) (lf 1417357)) (node (lf 14967038163) (lf 999873890375827464) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 990899678751719492) (lf 8389615675) (lf 8389615675)) (lf 864785690951942188)))) (node (node (node (node (lf 1335429) (lf 1116999922454822970) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 9372063007504822370404) (lf 16040583343) (lf 16040583343)) (node (lf 136353670561944) (lf 999876089398542348) (lf 136353670561944) (lf 136353670561944)) (node (lf 139105067180253) (lf 120954869743696) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 918828892453732493) (lf 1144008873016803372) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362543129) (lf 122057803939854) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 15838576654) (lf 6913040483) (lf 6913040483)) (lf 3440927)) (node (node (lf 10805813403) (lf 6862945485923151052828) (lf 10805813403) (lf 10805813403)) (node (lf 1581121) (lf 1112497972765573188) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 120958090969136) (lf 1941739) (lf 1941739)) (lf 3457381)) (node (node (lf 6778429485) (lf 9298185926231953539112) (lf 6778429485) (lf 6778429485)) (node (lf 1794253) (lf 74775380738056) (lf 1794253) (lf 1794253)) (node (lf 2023651) (lf 891800692518862880) (lf 2023651) (lf 2023651)) (lf 900827138058944536))) (node (node (node (lf 9463472261) (lf 1035944475614822484) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833297) (lf 806241099449761800) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846151899) (lf 8117261023746805940236) (lf 16846151899) (lf 16846151899)) (lf 1148553160883421374)) (node (node (lf 1237015) (lf 1135032460087623780) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 974928) (lf 1564859) (lf 1564859)) (node (lf 130307497681093) (lf 990888681219162126) (lf 130307497681093) (lf 130307497681093)) (lf 3522869)) (node (node (lf 52228882915343) (lf 7896017197248293535772) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 999907980940656710) (lf 581699) (lf 581699)) (node (lf 139104396091565) (lf 130855172161606) (lf 139104396091565) (lf 139104396091565)) (lf 3309935)) (node (node (lf 3825606697) (lf 9371900847131911159852) (lf 3825606697) (lf 3825606697)) (node (lf 14966972615) (lf 8191047997842755108872) (lf 14966972615) (lf 14966972615)) (node (lf 7852433461) (lf 8781713116566119088160) (lf 7852433461) (lf 7852433461)) (lf 131954482839580))) (node (node (node (lf 1122313) (lf 136355549569144) (lf 1122313) (lf 1122313)) (node (lf 1482931) (lf 98415418540040) (lf 1482931) (lf 1482931)) (node (lf 9298154428528259072156) (lf 8117450174931155845132) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326211)) (node (node (lf 10330428900450345598984) (lf 7895918115857467949080) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953493661) (lf 1112510064575086618) (lf 12953493661) (lf 12953493661)) (node (lf 16175128805) (lf 120952453726222) (lf 16175128805) (lf 16175128805)) (lf 3195205)) (node (node (lf 18144022470681) (lf 9372062967922403770396) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670172895966150788) (lf 1112518865097424988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735787) (lf 7231916395095520575514) (lf 140203907735787) (lf 140203907735787)) (lf 3375485)) (node (node (lf 128654538801314) (lf 8412553066105004310580) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832804051) (lf 882780299124572168) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 8707863098672456384560) (lf 2089207) (lf 2089207)) (lf 878300894658461736))) (node (node (node (lf 7379454317793297612932) (lf 774706006990356510) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564851) (lf 999897532962947084) (lf 1564851) (lf 1564851)) (node (lf 1004422578034032798) (lf 8191345237617185357836) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 9150422813661565763608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358271) (lf 1112518861070893088) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664420122824) (lf 10335420442) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3293521)) (node (node (lf 7084274890716363292816) (lf 8412553054010376405022) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120437257) (lf 7305541231908302716936) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 8707854079378573721626) (lf 16175194289) (lf 16175194289)) (lf 107213927612460)) (node (node (lf 15906250925) (lf 9298185936127558189114) (lf 15906250925) (lf 15906250925)) (node (lf 14430036119) (lf 8191345235418162102280) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 1071964472044535876) (lf 16980599019) (lf 16980599019)) (lf 1026927928967725100))))) (node (node (node (node (node (lf 90119) (lf 1144021519279570988) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 9371909869724328706120) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150809) (lf 999873892657643528) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 8191345269503022563398) (lf 17114816699) (lf 17114816699))) (node (node (lf 221195) (lf 1116979578671136798) (lf 221195) (lf 221195)) (node (lf 2023615) (lf 135799082319884) (lf 2023615) (lf 2023615)) (node (lf 6376104017) (lf 8781650055176219508748) (lf 6376104017) (lf 6376104017)) (lf 3522835)) (node (node (lf 981871590655615122) (lf 9298122867041077215256) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341855) (lf 87969521131552) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664285675688) (lf 107762877497376) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3408215)) (node (node (lf 864779649611399312) (lf 9298122870339612098590) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1646791) (lf 8781280757807751200776) (lf 1646791) (lf 1646791)) (node (lf 958547) (lf 792721500716531744) (lf 958547) (lf 958547)) (lf 16107307075))) (node (node (node (lf 1335443) (lf 1026927930309902400) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 630578722608611336) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087635) (lf 87970325725196) (lf 6376087635) (lf 6376087635)) (node (lf 16980549853) (lf 8707863122861712195676) (lf 16980549853) (lf 16980549853))) (node (node (lf 88520417976457) (lf 1116994971833925690) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526453) (lf 12013797408) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 84670985486350) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 10805813389) (lf 6862963500321660567580) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664302850080) (lf 999906875724562483) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427)) (lf 3506535)) (node (node (lf 10773348927599370633220) (lf 7822257251347178405932) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1794243) (lf 108860778528776) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 990879885126402080) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144021517937393688))) (node (node (node (lf 1543577607) (lf 131955758227542) (lf 1543577607) (lf 1543577607)) (node (lf 7084346957107568115856) (lf 98415418146824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8389369947) (lf 8117288045344570212364) (lf 8389369947) (lf 8389369947)) (lf 8658083961)) (node (node (lf 5838725143) (lf 6641530511643681980440) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 14898937907) (lf 16845856923) (lf 16845856923)) (node (lf 1099008066820260036) (lf 107757508788238) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506487)) (node (node (lf 105014166282395) (lf 9150422815860589019164) (lf 105014166282395) (lf 105014166282395)) (node (lf 1859779) (lf 135802974634054) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 15972810832) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539315)) (node (node (lf 97318121824393) (lf 9372062976718496792620) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 8117288043145546956808) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 8191237171017337569328) (lf 16980549861) (lf 16980549861)) (lf 878296495940796446))) (node (node (node (lf 9740205152083657170950) (lf 1144052856904466556) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7852204085) (lf 792710503654096908) (lf 7852204085) (lf 7852204085)) (node (lf 8523604055) (lf 891789697402585100) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 101715631349897) (lf 6862945483724127797272) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148121757) (lf 882793492458659872) (lf 12148121757) (lf 12148121757)) (node (lf 16175128745) (lf 1071977664975962126) (lf 16175128745) (lf 16175128745)) (lf 3227975)) (node (node (lf 2214830105) (lf 6641602572536254922782) (lf 2214830105) (lf 2214830105)) (node (lf 12027736542807803314182) (lf 1071978769118249054) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773485287) (lf 8191237158922709663770) (lf 140203773485287) (lf 140203773485287)) (lf 3539325)) (node (node (lf 3288702989) (lf 9371846808334429126708) (lf 3288702989) (lf 3288702989)) (node (lf 16443416773) (lf 882780302345797640) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 8781541999571487998020) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1026927928699289640)))) (node (node (node (node (lf 286731) (lf 954870335466537012) (lf 286731) (lf 286731)) (node (lf 61027123585039) (lf 1144046260170244168) (lf 61027123585039) (lf 61027123585039)) (node (lf 16711852233) (lf 9395355660) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607277) (lf 8781650087062056714310) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1206988891270258698) (lf 837764098355052588) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 98417028366350) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376005665) (lf 1071933685718958092) (lf 6376005665) (lf 6376005665)) (lf 3522841)) (node (node (lf 1286173) (lf 6862900449926877265948) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 882802291974373424) (lf 17114341567) (lf 17114341567)) (node (lf 8255283307) (lf 122056528871456) (lf 8255283307) (lf 8255283307)) (lf 3539287)) (node (node (lf 3020234787) (lf 6862999535715749363752) (lf 3020234787) (lf 3020234787)) (node (lf 13490495625) (lf 720650709317566472) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 8781442900588476366880) (lf 811091) (lf 811091)) (lf 139651064135806))) (node (node (node (lf 1089541) (lf 1135014321366990912) (lf 1089541) (lf 1089541)) (node (lf 106114751783085) (lf 74774776758280) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255135771) (lf 9395896332) (lf 8255135771) (lf 8255135771)) (node (lf 70927023726687) (lf 1071977666184069212) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87970662154376) (lf 1135017066924834888) (lf 87970662154376) (lf 87970662154376)) (node (lf 12953526425) (lf 16577331248) (lf 12953526425) (lf 12953526425)) (node (lf 64328745918533) (lf 999887084514967566) (lf 64328745918533) (lf 64328745918533)) (lf 3211569)) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 1071964475467087940) (lf 12953526449) (lf 12953526449)) (node (lf 1639378441399517284) (lf 129755526299716) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195245)) (node (node (lf 11745435815) (lf 1080973873275011116) (lf 11745435815) (lf 11745435815)) (node (lf 14832738501) (lf 129751499767816) (lf 14832738501) (lf 14832738501)) (node (lf 8121131093) (lf 8191345248612301635616) (lf 8121131093) (lf 8121131093)) (lf 878296495806578716))) (node (node (node (lf 4764852231) (lf 131956697751652) (lf 4764852231) (lf 4764852231)) (node (lf 8855301943827497287824) (lf 1112510063367127048) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725718556701) (lf 720652914783420428) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590849)) (node (node (lf 10671546503) (lf 8486204919017992585240) (lf 10671546503) (lf 10671546503)) (node (lf 16980123835) (lf 16577822828) (lf 16980123835) (lf 16980123835)) (node (lf 16040911075) (lf 1071964470836232206) (lf 16040911075) (lf 16040911075)) (lf 3440955)) (node (node (lf 855771900802187414) (lf 8486466129995403804700) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11953940559313576148996) (lf 135804450734160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 12416589993) (lf 9150422825756193669166) (lf 12416589993) (lf 12416589993)) (node (lf 6107586579) (lf 720650715760164872) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 8191246178216592326704) (lf 16443547829) (lf 16443547829)) (lf 1026927928028200990))) (node (node (node (lf 92918464454789) (lf 837755302262030364) (lf 92918464454789) (lf 92918464454789)) (node (lf 466967) (lf 891789696731340812) (lf 466967) (lf 466967)) (node (lf 69825364451359) (lf 8781541968785162420236) (lf 69825364451359) (lf 69825364451359)) (lf 3178765)) (node (node (lf 828750302635278472) (lf 9297969744653746339864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864793395117523100) (lf 891800691847618592) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16175112361) (lf 122054381387790) (lf 16175112361) (lf 16175112361)) (lf 3162443)) (node (node (lf 88521357598865) (lf 9297933719155262193694) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 130853897240686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017710) (lf 891797393983979546) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3441023)) (node (node (lf 1450157) (lf 9298276004821570879540) (lf 1450157) (lf 1450157)) (node (lf 52232641470535) (lf 8707754990291166740488) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 107760730112068) (lf 2056315) (lf 2056315)) (lf 1135014319756378152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320561684532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 9298185950421209350228) (lf 16040468655) (lf 16040468655)) (node (lf 117661972889752) (lf 891789696731037708) (lf 117661972889752) (lf 117661972889752)) (node (lf 14020102025499227619436) (lf 999920069864292432) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 774704907479523460) (lf 131952939237420) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825639449) (lf 12013142030) (lf 3825639449) (lf 3825639449)) (node (lf 8657805345) (lf 13288128526) (lf 8657805345) (lf 8657805345)) (lf 3490077)) (node (node (lf 51129505521677) (lf 6346436651858344083484) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819226783) (lf 1112497971423395888) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235)) (lf 3440993)) (node (node (lf 6778363945) (lf 9297996775047603634216) (lf 6778363945) (lf 6778363945)) (node (lf 1486246157188874250) (lf 990866690986328072) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2007267) (lf 8707745996286051516448) (lf 2007267) (lf 2007267)) (lf 878296495538143256))) (node (node (node (lf 106501) (lf 1135017070347386952) (lf 106501) (lf 106501)) (node (lf 132503030833321) (lf 806229004821676040) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 130851279847436) (lf 16846135515) (lf 16846135515)) (node (lf 1148555360443678942) (lf 1071986462277091436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10109185075051814371347) (lf 1144031962760986710) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1414164371814629402) (lf 13289021510) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134604257418382426180) (lf 882802288551657486) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391797)) (node (node (lf 34636831121423) (lf 9150368772665060474908) (lf 34636831121423) (lf 34636831121423)) (node (lf 869299194036617376) (lf 990900781685899334) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104396091627) (lf 120959567364166) (lf 139104396091627) (lf 139104396091627)) (lf 3162479)) (node (node (lf 1384489) (lf 8412670155297269645356) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 7305604282303086018568) (lf 14832738445) (lf 14832738445)) (node (lf 8389566517) (lf 8707863089876363362336) (lf 8389566517) (lf 8389566517)) (lf 900827138327379996))) (node (node (node (lf 13355901063) (lf 1117019164512288870) (lf 13355901063) (lf 13355901063)) (node (lf 483379) (lf 1071955126732570632) (lf 483379) (lf 483379)) (node (lf 995415378645057692) (lf 8191147079233580695564) (lf 995415378645057692) (lf 995415378645057692)) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 6641539518842936737816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980074669) (lf 891811142845382682) (lf 16980074669) (lf 16980074669)) (node (lf 15503777959) (lf 1062958370958917646) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 999903581619609750) (lf 9150620974244193681436) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7822338331541218279556) (lf 1112511168515915868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1648378493627318318) (lf 130857722298476) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3539321)) (node (node (lf 12550774947) (lf 9298276001523035996206) (lf 12550774947) (lf 12550774947)) (node (lf 1744981) (lf 8117360100739585015816) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 999895880608383024) (lf 974951) (lf 974951)) (lf 1144021518340046878))) (node (node (node (lf 6198790635083801870468) (lf 1134992877669023772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515687) (lf 990868890009886732) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 1062926485121794060) (lf 140202699579551) (lf 140202699579551)) (lf 3326221)) (node (node (lf 50029859676187) (lf 8412553050711841521688) (lf 50029859676187) (lf 50029859676187)) (node (lf 1135009372759752860) (lf 999887084515123232) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16712081577) (lf 96767358402586) (lf 16712081577) (lf 16712081577)) (lf 3178833)) (node (node (lf 106113677893785) (lf 6862999530218191224862) (lf 106113677893785) (lf 106113677893785)) (node (lf 44535120453701) (lf 5903588682303826657288) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372022478413690945710) (lf 1062934181703188506) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 107212988088350)) (node (node (lf 1941677) (lf 9150548933142830039098) (lf 1941677) (lf 1941677)) (node (lf 14430134471) (lf 1062924286098538504) (lf 14430134471) (lf 14430134471)) (node (lf 8523833435) (lf 8781650085962545086532) (lf 8523833435) (lf 8523833435)) (lf 878307491996762156)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 9372081021903331885156) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794139) (lf 1062926485121253388) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 1071978764487606352) (lf 16980599021) (lf 16980599021))) (node (node (lf 918828892453707908) (lf 131953073455150) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120705081) (lf 129754385448974) (lf 8120705081) (lf 8120705081)) (node (lf 7181492323) (lf 15972810766) (lf 7181492323) (lf 7181492323)) (lf 3490079)) (node (node (lf 121506840682651) (lf 7822176177757792567324) (lf 121506840682651) (lf 121506840682651)) (node (lf 70922862583857) (lf 107764152664132) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040943843) (lf 122057602613296) (lf 16040943843) (lf 16040943843)) (lf 3359079)) (node (node (lf 10773132750418941853700) (lf 1144046258022760488) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1925325) (lf 84671522357256) (lf 1925325) (lf 1925325)) (node (lf 2023603) (lf 8117459193125526880288) (lf 2023603) (lf 2023603)) (lf 954870333587488792))) (node (node (node (lf 13221568645) (lf 131955624009812) (lf 13221568645) (lf 13221568645)) (node (lf 106114751733905) (lf 882803942382665736) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 693631317019148300) (lf 14967070875) (lf 14967070875)) (lf 9408965512754617893054)) (node (node (lf 1677910035) (lf 138554572406908) (lf 1677910035) (lf 1677910035)) (node (lf 1532059) (lf 2023504) (lf 1532059) (lf 1532059)) (node (lf 16443613413) (lf 999895880608120846) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 52228882882575) (lf 8412526031313100505116) (lf 52228882882575) (lf 52228882882575)) (node (lf 680003) (lf 1112511167039520838) (lf 680003) (lf 680003)) (node (lf 132507057627309) (lf 13288603718) (lf 132507057627309) (lf 132507057627309)) (lf 3342703)) (node (node (lf 3288670217) (lf 9150611975841031946284) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 8707556831907562078216) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 1062937481580478496) (lf 16980582645) (lf 16980582645)) (lf 1116999920441557020))) (node (node (node (lf 40134926082057) (lf 138554572824700) (lf 40134926082057) (lf 40134926082057)) (node (lf 1532083) (lf 98415686041612) (lf 1532083) (lf 1532083)) (node (lf 1135028616360984732) (lf 8191237151226128269324) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3416479)) (node (node (lf 1261038684137005064) (lf 8486213926217247342616) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16980123829) (lf 999897533902471194) (lf 16980123829) (lf 16980123829)) (node (lf 16711999717) (lf 130849266335758) (lf 16711999717) (lf 16711999717)) (lf 3227973)) (node (node (lf 2214846493) (lf 6346436652957855711262) (lf 2214846493) (lf 2214846493)) (node (lf 1630279) (lf 1071977669606621276) (lf 1630279) (lf 1630279)) (node (lf 140203907735783) (lf 7305703371390492999706) (lf 140203907735783) (lf 140203907735783)) (lf 3391869)) (node (node (lf 128655344124076) (lf 8486340042399976734772) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916741) (lf 8117450172732132589576) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 8781650074967428808752) (lf 2023655) (lf 2023655)) (lf 878304193193394216))) (node (node (node (lf 7379454317793767399558) (lf 810734804009386014) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466535) (lf 999876091076919308) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 8707854071681992327180) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260687)) (node (node (lf 85232590957989897477251082) (lf 9297996766251510611992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 1071944679626792992) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664420122792) (lf 120956614574106) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3342673)) (node (node (lf 725166411895472272) (lf 9150422816960100646942) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1477224663142137864) (lf 630578719991365640) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177905) (lf 990876589007536154) (lf 16175177905) (lf 16175177905)) (lf 107214464483380)) (node (node (lf 130304007577741) (lf 9150620990736868098106) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 8707854069482969071624) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599003) (lf 990900775847329862) (lf 16980599003) (lf 16980599003)) (lf 131952938606636))))))
set_option maxRecDepth 524288 in
private def p27228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5435346838daa1a0a1cbc75b072d005e3ad80168d431d6c350470d8e321c32381c7190e051a5e38c86968e231d0438e46f38ec21d1232bc7610cad1bc63b0875e8ddf1d8438d46cd8ec21b3234cc76b0d3119663a486588dcf1d2437346c38eb21b0a32ac7590ca91b1e3ac87368b231d1c2c845158e561452218c71108610e5e37883968d8b1bcc1cb46c38dde0e5a138c6c704e11b0636282708d0f1b0c13846858d8209c205bc687016d195e34280b6802f195c00b465d8cba005a32cc659002d195632a80169c9702147254f65807e0d6276ec3411db93a062ee8e809cef177473b437386860dca1b5c34306d518de2ee86368c7f177431f46398bba18e21eac34507a90d5e1a083568c7b177431e4e3d8bbe38f21b8c34306e10db61a1836c894b0d1c252435586820d521adc34106b50d661a083589c9b0efc72644038bc2100a71fc3411c7d3d8e1eb845683af009c0eb810a9ec31b743344f5f877e0eb279ac4371e693d761d78f049eb70ef475a473d87320e8c22b47138e261cf27acc4bb0986169a1aec34107c60d7219ac3351e993d5e0568f3b87263cea32dc03903da12cc32d417f810a19a433d806301420354097817e9e9b01447a64f55865a08641274f53836e13242804f5181560edc0948f4f83e202727a1c0831e853d1e0538f469e9b014c1474e7b8a161562355c3af015639ea108c2710d861d443558210883f183420f84549e970f04219847c9e9339cc2984f47876e04a47a2c03d01313cfe1bb80391e7e0f127a1c0311e8519b636a866c9e873cfc79e4f4187da035420b4e7d823e39f279fc6f90ce2022a79ec37b07893cee074808183a201fe03f801901013ce6291821703b93cde0248ef29ca309c42c88e510d813cd621a85a69e67074c14746c984e21b6436446938eb61a4a788c5251e21136e28385050942136a763c341075e0e4401f8ec69e6319a4338c75b0ce13cbe1a283ac9e5b20c4323882c9e57158c7804f298c0a18ea793c9a10c8e268a792c5270b4d1c8e3a887229e47148c0ef46b38daa1aca790c3d10b4d1d163a285908d3f1c6434f4f1f9e3e169a397c72f0eb61be2034c341075e3bfa033c0690002019a38bc74f0e2d1c263a887089e3f0d1c29283ac9e3b149c29285a69e3710cc22d4f19875a3c5e290851f0b4d1d0e1a0803f071e0d62380c7430e013c5601483ac9e2710fc0844f11831a078a787c63509013c3630081e28f531ea40b987b49e170d1c2d34f098036042a783c43f021919de36a86769e0b0f8c22b4f038a4615ca780c52303c600ac1d64eff8a460eb277ec52303c53bee21f81069df300c40464ef78bc217742424ef58bc2177423d4ef38062019239dc2bf02111a5639d86949de300fc03e4eef80aa0e141b74eeb9dd60232776c26304c200b2775ce450a653ba6269838306dd3b9e6fc8ee5892637c2358c7130d613b8e1dc809e9ccb0ed47324e39835638e2399c7130e65120e1d9809e88ff120c1d1847e9dc30e941d5847c9dbf15842ae83ac9d33177418a8e988c77177431d4edd807e0e3c1ad46798cf21d643334edb84f209d40ac46f58dea0e5a76cc6dd0df13b5e33b86d50dfd19ae3a4866a9dab19ec769c75b0e5d3b4627b841a8577095c07a82ba9d9f095c15d47698ed61da2766c42b027a03f2142c285066d3b2e761808c9d9319ec36ec75b0db93b1e1f183569d8b1a443374ec38cee1b543714ec18dce1d2433e4ebf8bae38e235cc7510d711b2e3b586ca99f3045467c4ebd9d3a09a235bcd071856044467c465f8cbe1adc1344ebb8972169a751cea304d13ae674f82689d6f03a403c4eb587f211f2759c0e903013ac61ee85a69d570c642b847058ba616bc72085e91d561c1235ec5cb04d5198e33186bc84d309541344eaf8bba17ec31b4ead8ec21c02755c76b0e95071615185d303893aa62258ea781ea33fa3a7c7510e9d3a9606e86a98cc21d520e2c1c50bd21aa43a087529d473a6c3a641558636053a0a8c151050a0552750c30f066d1c2e38587258e821c9274fce9d01b51d0e3b0868a8ccb19943a185909d3b1a2c74dc7610d6d3a66303863a8d7f199435f82708e3f1dac38f4e9781b6393e1388e4f0d113a5608b8cf49d2713541474e918b9e09aa747c3931d1b03a403e4e8b86ee2912346c11502223432330c6610d193a2612f85dd0c0e169a135c25d04d53a1e2fa82b89d0b0e4c03d4e838ed61c12740c5fb0c7139fe5bf8b7b06ee2df273ec439020d39ee0948e798082026273bc30f0c7539d61fc836c9ce71cc436fc7490dbd0fce2ec83f29c7f010471f436f86860dba738c0410766026a737c3ab08f539b601b81e7011a1abe11486710eb61aba735c2170ae1196e04686730cb61b7c1a74e69867612cc01d834e9ccf0f4c2d34e658a3a0eb2731c1f90a8d1a9638986a49cc310ec2d34e5f8416028a72ec43f0759390e01b8e43011b020c0464e5b807606fc1bc8e5980920192051c0850145395e011801d1cab074403d4e53855e0cda728c7610e891b963ac86e49c9f1dac35f4e4d8056008c269836e9c97013c0514e498cde391e3ac867881c3038414746918eb21a42722c7330e2619d2721c1a30ce61a8e3a486a28573095c15c4e41878e0fc271fc3b306b115a62ee85691c7b06cc26d4e3b839e07241474e39893a132a2f2c5d30bc9) (q (ReplayFast.packedGroup 6 0xe7422f50c9822207ac04740cf819e032403c50c78072421281bc03d206d3d3e0968f4e86cb013c1b250c583f2430e28e81e0a1830e7c1ce82bf217f042c85ec02703c142ee0248364a1733b641a650b7822a42d601c808a83b30064010843902460eb408581d9013d42ce15f810aa06f0ee481b454d8b5a17922a2c545073e15322c3c0c3052e036c344868b1d063a6c1f8858704d106c60168eed03620a3a2ffc0c102c203722fec5fd0bfe0eb23a4c38b00aa1d22858c3b70252115a857c5fb0c5542b62d885e8a15716d422786189d030c642b18e80a1533b7c31c46998d321a22853c52b0d85429637d83c4a1470f1483c80a2a143145c2a4509f8bf618ea7b9c085027a10ac7b980a0a13b02ac04e509b88660f041d65099806e07b40465071a0e23cf284bc60d08a94256361872d0a65424e39187090996163c1f85091874a3b8423d831b0c71423e1d58546a11b047c845c43908ad42261d58456a10f00c4842c11701153fb60948feca10710e408540e381d6038c14750818d2a199a83fc5db09fd196632c8672a0fb13047d3507b8d2a1bda83cc6830dfd41de09880a08d4f1a9c39a50758cda1bfa839c6570d0941c637386faa0df1bf41e2506d806214c4835ce4501193b5e76b808ca0d310941cb5011a0220fc2833ce470d591b4e36987289e330d0c78c50659c8e4122831c02100f9418621f8156a0bf145c2b94f738d061bd2764c03506f23ba4764834e8d8b3dcc362505586f200d482a505b83d2416a82ec4c1071a38fa7dbc3b91f6d416e2859051204141660db824aa0af19b403250559cb612cc7b050538dba0d3a819c43d2065414639986c4a09f1b243ab504d887a0eb2825c03b09660d42824c04f01410ff61fe836ca08f1b2c15c4fb587223ed278cc3bf1e31411610580a4a08701541a183890e31409e01e9026a0830edc0918098a07f0a642f344a389460dca81ec019202540ee22d84570b9217f42d35039870e1d22809c343070e1c6218ac607062a18e2242c10d2026121281bc0a9098b07fc04d44bd897a13142d350359da64072819c527075940c62ab902f8e261a02816c1311dd140ae1f1838106ad40a60f8809ea04f02a4812c1f10135408e02083b307c60e341ab50218966407280fc3b50a8d407628585309e67072c799501b81da039414750198866399280bc34b104d3ab633486711ed50ffe1ff83d48e0f0f1c1f883d91d5a1c1a80ac425026219fc07e5013858a0b1c31c50118d921c3a7afc3431ebd403e09780a0a01b13041aa500b80b20a3a804c1390141401e28e81f3200b15fc2a3500387ea0f52800c04f026204447ffc0a11c92022a7fec04500c53b0e761808a9ff7148c72e4ff983ba07840d78ff78622087a7f8c3b91fe13fd601e80a701313fce26985009fe307e404f4fef83f202727f6c3b9015607fc04e4feb89ae0dc27f4c1e701193f9e0c684a49fcb3f647254081815a02027f1c21303b93f8609e80a49ceb04bc73a4fdf8d7e3f7634480dc9fb70234761cec3069d3f6633d867101193f5e1b38203099215c27eac6770de93f4e28d851902013f4679a85a70a360eb27e7c4a7069d3f3622182c702153f2e0cb80649f9307cc2a34f0f8a2e0efc2bc8f0e9ebf145c7af4fbd83ce06fc7de8f369d830d9c7608e4a9f8f079c0df8ef39df23cc47794fc58a3a07cc0ee4fc38882169a797c6230c3a3cd479785a69f830ed425f84b91e6a116c22b861d1d613efe0f38e5b1f7b3cc477c4fbb827a02827dcc3b9007a029c7dbc1f901351d261df87489f6b0ec42608f649f6739247254fb18a3a3ebe0f98fa29f4300fc7d04fad8cf619c40474ebb897e3aea7d5c399074a151a360c7250d813ea628b857b0a8d3e9e28b85790a8d04061ef83e70b4d039e212810081c3039c0704eb786ea3ada7d2c3fd01a53e8e1d8857f0982151a7d0c38500aa01e234ace47014119fe34a867f01413e7e05581f11f3a007404b4f9d83e23ce27cdce990aed3e66269836a9f2f0d641ab8f9587be173425d85a69cbb0f0472e4f938406028a7c8c40706d93e3e1fc836a9ec33d841a74f8d81d201fa7c5c66101b93e260558f889cf30ecc73c4f8983e239c27c3c0451cbd3e1608a808e9f070e4c20e4f818de61c827bfc5eb1e2d3df62bb847f1ef713247bcc3ed06d13dde21280fe9eeb00740ee4f738e26155a7b8c691084a03f400986c29edf0e4403f4f6d899218b42aa4335865a0cd27b5c03101153da62918f67877e3c3e26985709dd301140504ecd83d63be275ac045014539d618e8eb29c830a3c71cc4d503691dae046800101451d861058e4a8e3b04f438e875f801202823adc50b041615623acc433078212023a8c38706dd1d26269836e8e8f071c0e6828e8e8b01143a0c66f1c8e028a39bc3bd08663ad232dc33b0cb51cae1e08f0e8e3b021c766471b8bae38e238cc3bd1ce913362eb84cc8997175c265434d86760d321a8c33b06a10d3e19d834e856f095c15b43f18bb20fc236cc5d91c81179e2e985e68bd3174c2f446318baa18c21b4c33d06d10406043810081ff021c07f4363867a0d8a1b3c33d06cd03f604380fc814b021405240a1810a02821b2c33d06c9022e041808a811f020c04740918106024236ac3bf1dd102de36c80b68da71b64369468f8db21a3a343c7510d0d197636a865c8d4f) (ReplayFast.packedGroup 6 0x35d28fdc26304be042a8fcc48f093238aa8fbc37707893f0e2218fc2a3eb0eac22d4ab58a3a2ad28f9c027020947c61ce91ef8756152a544c3750e3106960d28a88a3db0e641d2854aa3d71784068828ea0ff177c83f51e9876a18a40958f1aa3cf00e41bb8ed89f2f0e347cb5015822640527b8c0871ee1467e757919ea32f16f48cb50eba1d605420ecc3b703b103fe08980fea39716b42f440b784b602da32bc25b0cad43fe0fb91ca828b02ac0a245258a4a43fa7a7c3b71e9d42b614c90aca00710ec8014f499e920d3a894c04122513f9e2928fe6a1db0aa48764ed99db20f128bcc3b522f14796056833304a13b6676c834ea0330ef41a19018a3c710e408f845aa3bf051c39d518f864608aa7f4c30b043d069601c81a5159212cc0f6918f23bd19662539004834b147432c8ac1076a00e431481f70a92152c253857f15523fa40f386750d4a06928f0c57f158f0ed4314851d0a9128c628585568cb328c432c90431572121c5634ab5857e42f408246599572196455a51df83da069238cc3430e31196601c833b010a096c12c804f06ee195432c86db08960d32518cab9146200e419d808504b6096402286550cb21b6c2259136a3bb085c78a465984b6096401c865921693aae755856ca26b183429a41a584b2095401b81a49ec744d47b190b4a3b70cec042825b04b201141be8035078a197437f44838082120a7b2c3851ec947661d98742897b10dc25e51d78092441a8eac37b06cd40860f49020a3a710cc22a51d18872049422e51cd829247328e7c1ef057a08540ed51cd887e047408351cb8a3a0af40ef4f7989923de423e51c9841639b28e3d01b00f9395601f83911ca9471601581dca3870ef41d651c186ee39a28dfcf3100cd05fe022817ea37b0ed422b501f8a3a407a8ddc3f9070e3e628dcc045201146de21386658cca1d7430c4f0b868a3c2a397c72f1e7946d601991b3837e452a7c7cfd70ccd3db61de83f91f1e3db423f505984064162735c5230afa39aa8d8c439023e3d728d7c4c1226546b61d88381201946ae28e81dca35300fc1c28356a0570ebc815508b876e422a8d3c1bf2299469602083e32251468e1fc8416a0af415c371457588421b0a048c1e7012115be2ba83a50add46861fd847ca33f18f474c830f05e946762fa8618a33716ec134519988d209ba8cbc44b2235185e2968616a32b16b48c9c2a30bcd3a0e741875ca32303440ac518f8d4a19d4046518d8d963a1a75ec0c11d7a035a8c5c5b704d146262fa8ecea30f0c6431e51858d2a3daa8c1c5e7230318648bfc6f10e9945f622e84a707ae0d42756c031008a3ab4032517b8096013434351798c521522067c07b019e3cca8bbc1b3043d419e0529067045545d608b808e853708a414d822aa2e707d48865171806e3fa28b7c439216545b631385a68e7710e4092873aa2d706fc0f3822c8ddf1bbc25b51699f0e082c8b251679f363bf28b2d0670451458e0fa809ea2c30ea42bb515f8ac616028a5c04906f6452c79e465f8b76197a8aec3bd1f1d45568aa80a2a2b70fe4891448587f210fc01084849f1b02b47c6515980aa01ea8abc39f03c1447e75a81a9008a0284018806301820c1488f4135809604d405051558d021c4c2ac515380aa0dba8a8c1db004e042a8a7c12f01aa06128a6c045078a452e83a8064a2930dec79e90751e6d03fe212813101fd451e086802703b5051609381fb012d02e605c8145020d45160fa8127012d423e1ce908ea28700fc1ad514184ae0c04364513f835644f624e84cca27704e48404137826e3ba278ac2bf03bd0b0e22182c31e2944e628b83b521363ca41d6476f8ede18c27ebc04f1c8e1b947eb80a29fdf0ee47f740fd884a044c07e472f8e5e14c289bc03506fa0d3289ac039069944ce1c683e3222143463728e47009e0d9405083ed21a114de1da83ab0a6e11721b3c04906cd44c6306852ea25f07ac046512d9e6a11527b1c10f1ec5165e2cb83eaa2570d0c1c087188db3410c69a43db852e036a137c0c70db1037e22485b507b5036606f826f01b143ae01380b921d6055a7f5c0591fd5402e02b900aa2530ecc1ab512786360432845c12321150ace03882b301dd449638e866ea24710cc1de847a9f0703a47c1512186fa011433786731c8e19ac05180a100ca441c06083050352447e1508e96a23b01241bc8062a2370f1c1ec5119808a3ba433c9106a22f044485a4f99877e3e62377c5e90dde1d3278acf15021544561c08354a22704f47745111875e0d52887c5af0bcd44361db812d013d4206022908100c9442e2348706a21303240ac510786fa00d4031510580720232881c04500922a52880c21b043a0a3a87fc4bb099e3f9a827d04f0bcd43f637b83c48e3b1a44723871ca1f719c487cc6f9078943de823874aa1eb12e479a50f38bc2176c20c4ec380723b0a878c4cf0ae143be2ef85dd0aed43b62e8826aa1d70c5c1898efc8edb1bc43b6476987ca3cd238ac7690e2943a676c83c4a07f16c481f50e787560e8c872c5df0bba15b2871c03321c3011403250df87560e7404f801d03c1437602b836ea1b7391c72550d99e9a01f2069c01b0032034a86bc50b0d851a5602286950cdd435608e90c0a1a707ac29950d1825e11f2867c03d014e01e2866c421072d432e202836c88bf013c1b3445988b2))) (q (q (ReplayFast.packedGroup 6 0x2b3297bc72d20391a9e35385308fe71fcc0cc87fc9d0b0e74316847a959f07447424acb959e2b2c14752f583de077a7a4c03b1e914bce24a848718912b2601c86710dba022c1a7834d021e2b22978ce9105e145b6310916ca54b176c2ef85930b3a4a928fcc49523f14b3e24b8e16a41f045c6a0505983de0772829d06102151d7e1ee83d481fb04c43af80fc9d5b0d3c1a68ac9894e0f5c90746d99d5a2b24967905320b21b62761c4971a911b660e8857f25e235046858117218e3b0c33784a70dca0e4c280848b0992350c22f86d8a5e34bb4977c49509323542976cfcf1a19430624a8c9aa0b34b2456450539eae3ab68298ba92182414c01c8ead011a19cc335866f1c8e2b240d280892526438455e92db02b602bc82c50c19932414e9058eada59e3ab45644fcf89263452756d2c920a62ea46a0804503ca15fc7568039021e045467e8ab5218204bc7e48fcf0141414e82992eb97564ba62498bb2a5cf0d3c0cb90e0a59f326456492c9193645462498ca095932b2432d8d111a8a12646ac4acd857e4542564cf570cb62ebc56492e70cb634449678d4495934ba4973865b1a8a056c32d8baf007202345648acd22414ba697492e6a1fb391c87e52e98cb6351432d9053175d4b9e32d8c9ca5cb045438e52e38afe4b5282cc1f300723be4339866b0cde391c2bf9058a5b70a840228eb5014206a496d51a3870e468a970d20d17fa123460152df83e615228f2c1d10afe07f48f252dd89262e72839c48d19d140b6816813720e54b6e0608e97860a3a5a96cc49318154b5e0c581e28e030f6438080daa5ab129c7e452d3842a43fa756cec3032e3ab2968c49918154b3e01c92b4a11f423c2208ebaa0a700e41e2914d0df2065c8294251865a094295dce4725754b3631483b50a95416687090591d694b2e200847ca59315fc963c51d24013eae2bf8faaa58b18a490752c382724122922c4c92489466622f83652092392c0d68ebf0e164662960c3291e994afe2ef85db0a094af609792bb84060292125c57d042e092a8b7c12522dd19961e786648e0f030c383526b84ba49aa7e7cfcf0cf54ae6046866f1c8e4a4c0b08ee89e07085c78152b7870e22427e7c6dd1f9d4ad61e286f90dee1bec3388e470cd63dac774815d1ff94ace264915ca5634ac4702837917f54ac61bb837d17e14abe12f826103c54aa630682f0a54f2ccc1bc8a46a0df28c4389906e9fab142c7ea522782923d6a835d06b0a691af617a86bd05dd144e95492a70cb6144c9549283244d4ab610b81ef04914aae0f78f38a553196c1be83770a2607b401c8f57011a19d433987330dbe4a0c5f884b3209614d41eb860d0c2649c45f552a79eae2ea2919d2330ce9144e2898f5703da00e404686750ce61ccc36f84b3209640741eb8c0d0a6a1834309927118014a9626385028a2707b401c808d0cb60df433a87330966144a951c023003a01e2950c05506e14a7e31086271e6a169c1ee83f70e7a0f54010836c9fcf13447f3529d8c1a49c294dc50b0a5d4a662ee856ea44348841e2529781c6106c2f6900a9fe70e1c7f95295878239aa949cef91e623ff27edc4a71fb54a460a4811d057e3c4a835c03920d54a369468186a51f402c38c528d8192060a945cf110b4d3f0e7e1810c9f0317dc7c0528987ae42e685c83c4a2b30e2c8ac52879eae2e52942d285040609240db914ca50b01148515283877e134c7354f638ce21b747b14eb187ca3ac2940c5d50bae1552792c1e31e223c928dfc1bf237e45c293fc4c90a05486e08f921a9e6f0de479b527d8b6e0a5c1348e9d01b149ee80e87350cee44ba289d01d1a8d10a628984290d8549e621c810c81a70fec06952738a16020c04686750cde1c4c93990d6a4ef171c26347158c621c5424d46af8d5e44ba93ad0431c6949ce2318554a4e304ac22c526f89323832936c0c301b61c0488d526b854e0a3a934d0fb225d499e37c92658ce245c2931c25f04c23bf2930c5ed0835439e0f28ed69def439c77b525f88661caa92ec11d07560422362c50b0d89496e2f085dd08fd496679980e100fd495e38d87270cc2036a92ac5ed051d494e2919166a4a3072c1c98f3323d6493e2ed841aa49b183422c524b8a160e5a924c70d07e1491e187863ca45f0e1c9175245840615ba921c6fb1e79490636f86fb23ed48fe1fa85a6a47b404c6dc5235810e48d291dc487179148e62858532a32b3c245cf4753a32a1c963928752a46f1c7c3a585e8a46b109486b52338e6614d27a4c4b31e9148c624a8dd8a45f1604456522d8be63942915c4a91f01471e1c991c6a45343a47344f498a163d22913c3791a6942562859094a44b062c71c505b8676416a911c01d1df9488686b86f6a43f0edc219812d08ad437e1be8ba68d47142c39c85590c5a1202007c6a3001e068a784c1f5057e048486090df1e12027a90ec6cd0d09486e21c8108a3ff021c8ff5219857e0bd290bc499180d485625981e90a613a563b484570c4e3cd23b4c45b0ed21162346c68d1d2a33fa909cbf1091a2fb217cc33305f148461ce83ab0a91483e1da85450a6e152a5dec42508422ef2906c4870926301a905c0391daf3b5c1e25209979e124c5e34fc98a3a3f22903cdc1091a36e2902c487092636ea901c5df06e548060fe91789fa30ed47e851ff88561b0a8fec4250842) (ReplayFast.packedGroup 6 0x10453253598d3a050a871c1bf21c541d61e290751ff94d5e2908f96a5cf00d433586df25cd4ae601892b8a6ab1b5400c8a64a0a3142c828901ca6a7407476a8760a6a315b47558f289f1f0de47c750d38a16434a8eec1ef23b94d3e1a58892a69b00dc046534b85c2357616681e0996f35746e3813d196d4d262b183190c714d1e00d802100f5442618b9108a68b008c00e807aa6873ecc8b853418842021482d533f83da34ba99ec31103c11af613a832b06221af299dcc59009e3052628cd2f03d231428b2d16501454ce603292db1ff94cd60fa8482a667484422d4f0588663c12998c4a106dd4cbe2508100a64b430c2848fd2a38710fc1a191c2a63f080488640fd8d26391c07e531980aa0dbc270807aa60700e419d8083084a1b0c3379070a34b0dd48d252bba256006481552b5822a3daa93cc131209147ee0538e78a19709a408c86970d75432628c84a4a18b103c8654f939c8e3e4a861c341075e426a2fcc5f9057141c608a808aa0c307c484e4fdf80de2c7a7a2d07123a93c1e5308b6d83da2ca601b8ed696030df45124ae5870e134c2824ae3824e3fba56fc37d078a41e47c34ad5837e39b2565c11f263d2ade5a2874916dd2a9e28b83b521352a7e14b8fde951f0ddc55b487b84be09740fd887a951b0ecc08d8f44951714249574a65876213041c1835894c309fc13e82730502257c565487b86660bba2d2c20324c505a610f92ae80df21ec037826104be05a410185a514be082c77e8a828b4b257c0378a61151e2a7c0f585a50df219c404790c9021e418454645a594ca2984547848f153a46ec54a8f3d0b4a28b2532c06f12be298454f81eb151e05a41018aa1255e0e7c1d58a650cea1ccc80e9239092a183454c845507c612cc5494a65a2e201ba530c1690406257c037826104be082c53081eb1dfa4abc5808509073e0eac532808d2192000456a8ae494cb19d439985310a6612543068b5f08aa0f8c2598b2e94c3098412f8efd16d905a60b48aa69307428c0008ed682d301bc110877703ca260c54581690ed6029433a86b11467058c11541698cf61a0433886b1011e05a4115498390f64ccc5324969806a4c0a4b3c3b10982150a4afc1f711c3098412f90c291070ddc914487f83ea1dda43dc1f500de08843bb47c786fa48a23bbc27f04fa098412f81db03c2148c10f474184c2097c862406f95562a9c998806e8b4b0f1424a91fb15310e961a080411dd901be54583a50e8204c4088806f03ca098412f8037011619bc95d81da81e300dc800406f874a1d04088808f146604c43378e470142010c13e828101e2053c3bb803f0eee1694037887d046e22122d2c5a50b36131c12e87c710fe220c0cc887a8f8f16942cd84c704ba1f1c4b489670332257a3e3c77700da08f411c88e102d6260a3bbc26104c61f1c3bb823d0fa200b23bbc7771dd91f1e3e38eec94671d0409883a5022219bc72380a10086412438e9185148a404c5294741874a28cc027874114c22b7c018837b25712b7e56a8a3694c31d04519804f074a2b7c3378e4714c2028256fcf07011e043c8304a61874a28cc56b8741009e2ca456a8ec714c12b5e1bb86d895ab4184087808f0cde391c99780a08e8328cc02783a504c2097c0f281ed15c6418408781db006e080c3a0808a954b00c41bd92b494670e945528a3315c628dc56b931915aa07b40228ef90cde391c8048adf225600648158a6094672a941d2827d050241840878a330cde391c99a8a45264a010c93c901302ad49e693c849514994c9612f826326494cd60229185265f40240979279092a4cba519c10f1ed628ca552c3a5154a19bc7839061021e00dc0454f07a1322b8a552cf07156e4cd4552927984be098c93c533584fa0a0482181569e0f391c783827d04c20a0412f8263154a410c0ab810d075607bc0f04f07892a2cdc0278f0720914c9e051820303f6076a1d2c3a526692b6e13f827d04e60a045654a61892a2b6a1d2ca61074a4c9c5525337876e409a1d2c3a5266b125456143a5874a098412f825d1e9e04b40fd82ef0462076a999c49915090e9613e828101e2053c098826104be07bc79c81db03c22a0c10183a50a120eac05286810e261564247862d090229f2998d32d155547ee1bb8ec71525418613e828104be098c082906123f54196832866e9e0f4024097932e9653097c131812f026204e456a8f0716514c9680480a1264a294a997c25f04c62b6c7838b54a65b098412f81f321854cae1018efca6530df436c4e8b86fa3a2a993c123263d4c960978f06a64716dc8ce532184da0ae298fc43923f54c7625f8fd0a63707b484c8e459c8a4072003c007001a435a98cc37d0cb53f4e1d783e323a63f4c8885317a2da115298ac5cf0b4d3876710848b1c394c4e0f78acc8ebf0fdc3af5311a4721ccc37e8f3ca60300c4980530fa46a1bda218c6c9086143d625f90f4a61b0ddc32d472f8a161cba985c49919054c261d1845ca60f175c1b3475f81761d7a982c0bb2005425e79a9096a60701241bb86f90dee1bec36e86e50cd60d3c8ea8065094e13240db84fea2630ddc9054fd3894e44c27d1d00d1fa63e8a25ec43509794c061bd8ed69eeb0d541ad839f1ee94bfe80e92fd894e44ca806c3b1071a403297dc1ed1dad13161dc84c4a537184c94d52f983de3c52566c439024a)) (q (ReplayFast.packedGroup 6 0x1d34378874b0d9617c4320860f066e26ac18682bb10dd17c68ce90ab0be226aa2a6c9c1136e26a44df898b138616d422785f5054619048c1440b8506102c2a6817b0566141c122875c90e734ac08b8d068ebb0224059454d88160b6c16e82c905be1d7443a8899112a226c326854d10e51d7616e82df11121d722a6d17f0a991d76141859903420b6c164875d03da37cc1ad8355114700748ab475d88160a0c16482df10e222a429688bb1166228c32685ab0bea46743b1875d0e9e1b2c990910e915316640d08d4c912714b46a648798b8a09aa38bc891112a223c436889310fa0d2c07a8d6488171714154826a8507104c1418393066622a2141c2a9271e102c2cc82dd05be22241419389271a05c4195847f11022d5c935428385520a0c19b82a905ba0b6c0d0859906ea102c45782df11120a0c0b888b502b609ac43b87170b2a21e4230863a8e2f09ac43b85a9113622643268716916b39e404e826b07320e742ca847d0c7622049ca8df0915f22bc16f859905ba0aa445a805d01dd22d61c98bd7016a2222457c59905ba0b7c0bd88891a3921d69c0844d10e9227644e844d0892247a44ec99b0896249243cc89b1132227443e86410e2921de0f381e918fd21d622589ba90e7226c44788990b564672016c3a7005921c645a88bd069622ba437c9710c8225ba435c30b03611db601e910c8c63141c28184cf0b01166616e82df21da11620d0c2db05ba0b7c8f881a1076a116a0d0c2dd05b621d430b81a10b31185e01e8ee283430aa416f82c905ba0b6c0d091f102120c34935859304d5166612e82a905be0b2416e82db03424e2443a887123e247b449688b70b3221ac9cd887710de21cc43688790bea0c042d986430c2e1db4318459985be0b6c0d0938904ba0b2416e887510e20b7c16d8545048a0aa42cc48b784ba0b7c16d81a127120b2416e887510e222da496c30d23d611ec0a948b78a8a0aa42bf8337061a24b4059868d21da22249c94871a3e205ec0b8832b01c20424496887090eb06849c482df05b647c416e82c9115205ec0b8832b021224b493588718bb617844408ae116d621d443848a9855203ba2ccc337061643fa0d0c2df05b616642a282c9046606822ccc283055216640bd8336914f483c6854889916e4e12443cd51022a30e243ac875110e03d43268876910f193445448758c9a2222438c875114e03d4443475187360ea42a5459985520a0c19b80e905b60b7c8f6859900b2135c3a8459985be0b6c2a282830af20b747f782db21da4b14154833702e20b7c06a826b0b3216542e28639125a100c438492da3da222c8f7848090e3105423f888106ea21c45fe8dd9237e31f2438c8b727062574438492b86fa482a38ac5f108d60c1c38a42bb86020aea38bc5e509371c5c24d492987424582493c3030eba467248bc92d125224bc493892b122e16d432083030e96464a4b6c96d08d6271a4aec44927421934321895ca7434e6c715539f804e078a9cec48b090e361a9cdc86b08d621e2984c39926114e66225844d142d4e5e0388502a72b385c9148e26a72731f4641848d18e522de087844d2705222e1cc839d0901220645b888b08ce220245bc46908d622da741c4491d06186a9c8c39b074e115a9c7c17b00e603ba9c6c2a9072603ba9c5c30d02094e262ee830f24d5287e323864d143d06ce18585df036649aa082c105029d3b7676e80eea0a728743218a1a820b414c0825387875200ac0f1529380624a4a9c2d383089221c29c1c877089622d29c0c92d089224a288fc6730cd619bc723911e9edf03a47b7537f873215c297bd23525ed433e07480550712433a804cf3326ad0d7602083b706b93e361fc87191eb605347c64fd980723f64804529789d61072760c04f1d813e7600e8f9c9f1b3fac94b474781c6498232ec13920890cd606a841a865b1b6c72386e5209211a41b241cd842e3c8a0e3c6030c6d06be0d7821e830b096412d865c82ab10cc1fc87191eb6448c02b815481a703a47c681cd038e034c0a6814b23d6493c3a340d39f1a03a4056925b030a0cd4196807901a61d1a844c01b00420c24799807c834f0e7c84441a18a3a077a030c03300c100160d3800503410756141827503a94df609e9080a6f7020c79f53798a46430a88bc1110e3a19bc88b43038d960c0a913c43f244d3c667438f18a6ef01049bad12507660f048264f179e2e430a9b9d0d107563f5a9b8c4b326354dbe8078f6ca6db0f948e9536b873a41329b4c0270219136e80d84db0bda43629abc07f00f6014c80d504d868241347cb5125873e4d5a743c44308823d62193d071022a4492192c3011d0d09b6193826d06494d9e02a8385007e3e8403d840709c24a829b2c04103f23fc473881290169396601981bf1cb1489601f838500aa01f2902c21b24492ad60fb8ab4951b125490241d9804a076243dc0a7151917e6093887a86070c0c2fc475f88821d7a92fc14d24bd3bde1e08ef6a3bb148c8ee4af180de2bc27bec3c11ef940ee1d5903aa6c7180c1d64e55815a39527a0c3e31e8142c621990b0a333391c37291989d8315cc2b6820309923b027f9c4a7036e3fca7b4c2031ed14d8619e90d69ee304540988f710cde4214000800320293e467b2914307323e4207ec6f901fa1bda9afc3751f194d7601981bf00c94c7625c931ca6b7) (ReplayFast.packedGroup 6 0xf1483a81bb03821bdc72380a1060a030410847458a2e15ec900471583da3be237ac0850d851b5e321871487b311341ec4619854a16ac8c145af861e3ca21e3c5af078e1bca2fcc43d08f516d606180dc8b4717142cdc2ab04d50f6e060816107b50f662da82690d76198c381876707b2162c30c456583a2456203cc6292665014e0968fee80a301e4029805124b101e603c807b039603821d2c3790db10bc628586f484a73d5c129426184a62aac1998a610a520e92129c06f1575076e8158019207100b60ed802d03ca1dda0edd32d15b600b40f281db04a601bc0f68a7483b700b40f285a30b36098412f825d03b608cc11a82f11e9e18aa129c33304a50e960f782538b46166c12f825d05e20bbc095862a805b094c36b802d14ea07c436b83a504a600b453a80a9007a098412f9157013500b601686d7265a2b6c285826104be097401b81ef03b608cc2b243a584a61b5c1d28a97148e29d40f7826104be076c10183cf8e8a3be21d2c3a50dae07c436b826104be39c411a81da874b094c01686d704c2097c2bf8a97148e2c7c56d80450a1612cc298872d1c8e4c9a129c6d70bf221ac1298a61005a0e9480e87350e6619dc37e934d078a2c0453543a584a600b453086d709660e945354253805a094c36b83a594c200dc2858eeb0c1a01bc12f825d0749094e03786d71f1200b4435825314c2142c36b8a2514be01141c18a85079e19ec39c80a1025e12347b68a7c879f2984037825f04ba3b4c91c860d074b0ccc0f782f084a7298413f82530502016c1d28a2514be2884538872f0066440c79e8f45010a0cf48a5837b096212ac37c81ab0382064485190751da6492c00b820f017e48e42f983cf1ca121ae0378f570dad00b636b802d10da295c0e8886a90db00b45a88a6100de1b5c4368a830a263be459786710df23cf45a08b6f092612345af92bb16cd21b601686d716a217e62fc806e90d700b45a8806f0dae21ac2fc8a8290d701bc9af8f068edf1904418471780621c5c046475d9c8a3be238bcf311e6d0bf61be914c800f142c39686c725021cd43598e4704161d6c72f80a504560a6c17e800708de45ec2fb876e8e13476433d84a720691b5e0168a610b3f14a42c0426d8de61b5c1364565a5523baa131d03f089a4602114c20b22c906c60938e78805b15f42bc802d10fe2b6c0d88a75148e2a5c77c80450cde391c11441b183622a1452f8a25008a08a472386f7091a29f479e91bb14e108a6130825f04c506c60d88d25147a1594018892b1dae2c341ba86d51f3200641fc8493091a40ac5aa41b184c2097c11481b11df2440c33786711c8e1be479e8a9504c74cac05141b184fe0a0402d827d04e609842cf825f04c629148988a3f0a463bf41a0820303621d74017912e8453098412f8efd040608a45168a5d13060dd42468f9907f2294a114cef90cea1ac40df82288acb2c4c9808a3c805b15f443f857d0af21c243a48adb04c2097c2918efd040615942b18717005a2a145388a5f009e428c1bb8a6b1d8e124c53c402da13219bc723826104c621ac5a28a9501460294021812f091a00b42408b3c90d744c43aec66f1c8e392c5518a930926123454c90c315391c5e58c8a7516664d0c54b47098e922b6c130825f005e00fc77e82030e122c6453a8b33152e3ecc89747098e122c345358b1b26862a4a384ca8f24511a3633a83510e660f5c92685348c1f11dc18d80d10c76168420145218daa00641c18f99073e14841ab835907a23d622f8c30501821afa2f2c045011a4ae488f8ef28b330df483a454d8926125c6c84503873e149c7cb440b9b164e746c4435180723b2c1a842b3868a0d041cd845b07d50aa61858231066d0a8e1858233066d01ae03582a91d210a0e3b08d12838b21cc61541a18d1a068461841b38c0a3982035d0ed00d503be063846902861a7434d87090d9a0fc42c582ba812f31fc2598c5c80d70b7416d806b0552025c077806d0b32102c61882830552025c03580ef05ba0b6c0368edd0366102c16f81c510e230aa0e2c6131871068661381131849025e03582dd05be2224199806b081616640d082db05ba0b2404b81c510ee315204bc17100d6102c141859905b60b741648097054631741ad835500360e74447886d10fa042c07a8c3c854722449a78894812f39e404b41b380d6102c2cc81a10365025e04b809d00360e74085871683670b6c16e82c905be06cc0e2c097114602720d9c88918fd01b601e809680d706cc154817b01de01ac036840b034230d416d82dd013e0e7c1cd82c903be078413580270b2621aa0d9c2a910f20aa40bd80ef00da017476e82b308160a0c2cc82dd05920b7c281850703660914750854d0be207149cc819711390716307875d038a414c50a89fb143a16d449341c58b5607144c98a1f0bca45fc8ce41c58b560a8c2f4874d0de207144e68a1f23391d7650b8a1b133a274c2d781c48c1f14b43078a111342275c50c822306963712307c5ad032e3c9c4cb89a30bca0c0c3a545f18be214b40cb89248be324844a98955126a16ac0e2c1a9044607122a6c2db05ba0b2416f887518620cdc18688751d42027c44589170a9a17c44d889b912da0d2c6f845f18b5a17c42f285e905463c9c320898c8be31d3437885ad0be226ec4d389bd0c8246722f8c5ad0be226cc1a58d2a8be3)))) (q (q (ReplayFast.packedGroup 6 0xfac49d44799d0609ba13bc245061e0b6c170815303ca0b2c17180df020a03e492386390c06162413b846102b624c42c0853f075a11d4239c5871265106649a819912310a462dd85b70b622554275895a84ef0c3c31c86030bde491c0f2824505b60b2c17082e301be04140a980f9052e056c2c0853f04020eb423a80b100ba09dc06e85ff0186244213bc68904c70bfc82342559f6a0faa0b3c297231503e6122830f12920c740b392470c7216542f782b308c20e6c22d83390212056c0d49387040609542258ea90faa1e4c3b987c90b6e0a5c8c58d4f19fe347433180f904561d9c35690d70c3509563e5879f01ea274a0d4c7910f521ec43e0829707b63a748c5416787360e84795415383ea0914059410585c20b2c187824502e60cdc13c8153020a22dc014847313023b7a0a9c173061e091419b82b112920b8c17092470c7206a423984770b2a0acc20c40df861e091406f8173066e09dc0a98563043d054e12a80df02e60c3c1228337055a0a4413c894905c60b8416582db02ce1814131924702a6042c1ecc0271df9098e122830f01be05cc19b825505220b2c16d8633035226dc40541678c7618e4239847702ce23b43cc88c911fe239c76f864d0a7e0f640cc88f311ee3c442e68353098d059e23089b71272276c0b380c309350956187824501be05cc19b82b112920b8416582db13c223f44a382550c76118423b89f702ce161a12ac30f048a037c0b9833705620b2c40e8279035218cc0ab41a98c061814122924708f2271a06fc2e305c20b2c12282db0352037c13189e112fe251c5008255052e0574060918b0d6a1aec33080d700ba16244e783f313fe157c2c0820101611626122856303ee16021f9c5d7137d098e06f82e305c20b2c16d826309d613dc1f980c112ee25840cc897c87e70ac427a84f709d60914750815b061e0fcc4c7893913c627644ee82a1089a017c2d980dd0d121a2c38f86f10e36153c31c85ef0b3e186a1f9c58d07e60a5c2c489f08b1b0a5c4c985899d3e466a1f9c29700be037434581991d36462c4fe426389d613dc271899513be06644fc40df835209141878949059623f406f84e311f1037e1658245061e25240d488fd05b623b446c82e111920b8c47f85b7089a098c47883f308d223d420280de87e70b2c122830f12920b6c47688d9035223f417088c905c623fc2db844d04c623c42c48405137a0fca2c4c8f111fe23b406fc8f301be13dc47340df8b6e0a5413486bb09d61c0c47b834b01bd0fce20284eb09ee23d447b88e706c244fc38583f284c7102420788f511e6031c88541a9848a0c3c4a482e305c20b2c16d82630c764d2431c84610a9e157c0d4815b0b1a23b446488ff11d623e414c864d035a162448e458d854a163449c89c1121d1636152849b01821d5224dc2a50d52278c2d5864d089a126c2f341a9861e09144a482630c724d2417182e105960b6c19b8291055a1c942e989b7131e25dc49c89e3139203042d581a9060a2474326858d209d26fe0d685f08e4b157c2a788ed119223fc47588f911ce06a448e864d0b13162481f87250995260604a80b2929305ec729426385960b6c1318299054a23b23aac9b712ed098e2f782e305c20b2c122830f05b6098c19b82ad123a232448781610ea9247648e88d902be275a48ec1671239098e16582e105c60b6c0ad826312722524326903f0e9a3a6c8c542638bde247447688ff0b621934131491d8c3226044e089e28eab17bc2f182e305c20b2c12282db137e275c49c8949119224742d8864d018234942f38755037e3e2a4ebc9d711da23fc2d8864d089a460a4ebc0c10d52278c30cc64d089a18624e9c0c1117527360609140938f0eb429f858093873a942f449c181821aa685686a901b526fe4bb89b712fd26f606388f4937700ec85c49b9a31a1ad24dbc5b11d4642b24d9d0331e3d26c628b85790ad926ae20e84170bd648fa4d4cf87041640c24d3d205238d268e2f0924e934300e4897499d87c649c24cdc4b3209614d41eb929c932f15e4850498d9c8e142c361800d1cbd262e314876908b60d1c1d1892e8ed31da474a83dd22d9260e28e896d83ee45e21b5c5e10bbe0daa25ec4bd23e124be0fb851d1cca24bc96644379eb244ca21ac3af086a10dc7ac835507d225b24b8c4331f1925b61d183ab1e6a13444b684a492df0ed43148fc10ed2116c26883a3219225b6011836e92bb1be40f28ac892a715ec850492f886a0e8c98e492d9aba027a493c30b03c524961d4839b0402248630f854885a30b440f0461f8c3e1894785491f837e00cc33c4917825a4b1245ec0390c5245e42a181e51fb522ee1808ecf02861a7c36848b7861a055a45ac11d156922ce0aa9013077a0762457c00120f5034e1c780d2849707440f8824a80a315f40e880ad1eaa0142454c1eb203a1cb439a8e470cee397c000912e914707a444ec1bf22d1226e1bd8fbc9133453c03048958a423d9a448c51d07720eb2447c5f5057522261bb90d10db5077e0ee81df031a0b04080487f86fa0114973867d014521f6105862f0ab521e601a8f6121c1136602c84d906dd21d6101887183f246aa437c44721a521b67c790e08d8f0d3c25381f91f4d144628884cc8cf3011487086791cbd1ace105872d0e6a001c36386b30eb6192c115486b894e49ea108d14d2146) (q (ReplayFast.packedGroup 6 0x3cf48a58f45217213d437b86fb0dfe070c2eb849d0b721e2c372866b030a464c85d91070e961d34061871f078e1c14214871a864b0d041a18325256237a41bd8be686e70e4c3c14325803e009475b430d9c923be2180c03517650a161a08d3284f309e414242ff875e0f8c88a42b988660d041f483e113650ab628e82bf03ee4da40f04299857e07dc85f414982923c4a14acd51091a352a13bccf91a55095600c801b07ee0f541d1836c8483176c20a422fa73e042a0afc1eb0452082c00086ae8213087429182bd03c504161c18f9881bf0ab41208ea080d70ac406f810500d62744185822f066d01ae08280df00d62414158825513320a8450784eb09c608ec5048a0b066e0b2c16d830d13ea279c4c2825723360fcc35a410584aa26d44cc8a0f09d6065c50440df80d624140ad88b102f225340b9898501be030416f82cf13ce27d414b80db0d121a2c3658e9b0209037e0358905116205cc4c280c102f225340ad8a13089a032c4f382c913ea0c0407a80de81970a5c2db8eb880d7042413b89e705ba01ac4a680c90196261423f8a0708d2057c2088a0505be112c22c8dae84ef09544cc8295082210345028a070b7a09a435d8703232e446c4a6844905ca284a12ac4f7141d04260bd88b0820b09a42c182ba81f30e3c77840efa1f6023a06fc4012311035e1b08bea817b00b42ee830f02a60cc404a83a30b5e11c430286390abe03e4082934908c20b84171839d1e3610fc0ad80df048a252416d81e504aa017405380bd01ae03bc47288df11ba11346a08d3718620d8489888db071e34aa077c0f519fe03bc226890681df03d418080ee81af035c08480f512e625ec17f80d9231a1a22084ccff1a06124c67e40d781ae042417f8587130e098e4dc81668213161c4ba40d7852e0c0407a80c102861a6406b40bd861e025430293490b5e1184238815302b609144a482e105b602f44988473118902f618780950c0a18e42af810501be09144a482e305c20b6c05e89131282256446782970bea098c15c40bd81be0bfc17080950b5e11c418786050c72157c084815302b6041412b824512920b8c16d81ad04ee0a6446a88cd018e02f4122830f12920b8416d88c7012a16bc238829506e6230a14cc299064a0a8448d837389f23b42192c3f305731a242ff429981820a5c1f98fdc84ef2444460890d01862a7a12ac24503ea02c2084c5d70bb2253a07cd00b06e502f634286cd064902562c4824502a6079416d82cb05c20b8c06f810501f2025405e80b0812b080404a8580817b054c2ee830f066200b405e81e5048a0b6c16582e105c6037c08280f9129209dc08483db053213dc27a90d904aa14fc91185808533056c148805d053203d415c844d111e100608c86d08573242c50d82970b760ae21edc02d0a7613bc27685812446436215cc2a51d7a242a152c0f5089a432a14cc15b052201744c4927d11c50a4614c89b682130c3c16d82cb05c6056c19882770bba00b47a682e102120e4c12a83990a7e1604911854f0abe3c4403e84f709de3ccc14885ef05720f6c07a82bb054a1b4422281198d2e04621edc8d70c3225ea152c0f505761b3c3a783db11de27ac15291ca87b711343268d7e8573272c4f789ed12f227a419281ad0da63afa12ac45b057209542b08f0084ab0c3c31c85810b42095215cc393061e105c76f90a9248e180c23a83ac8523177431d92cb0b4d09de2ee802d0b2a18ec31c8561244646841e840dd81ea22ea05ec1e5048a0c3c16d82cb05c20b8c06f810502a603e419882571292177401682770abe158c04a80dd0b520a441ed88d5118a233c17f85d7035a02c491182b911a60f4414c864d017a413a1edc297005a17742b185a9012a157c0ad8257057202c402e922307a202f44e18957126e24541f9868907b50f46799839321b10ae62bc80950b8613ac27a84591dbe0eec8a180b0852316a42b1855f0a9e24344638945126225042fa81ad0bae0a444e682b90e52250c75f84eb127d0a4615285eb128503760f28245061e0b6c16582e105c6037c082815301f209dc04a85630abe153c4a483d11cee17bc06e890d118e24c44a08291054a0a844a184f712350a462eb81ad139a1ca42658ebf0b0a24fc15c84eb128503761228e770bde157c08280df061e252417182e10522037448988cf052e0ae44ab84eb09ee25440cc892285730c0487b85e881bb0b841718291048a39dc2f7855d0ac6054c198815b020a037c18789490596177401681e325ae008c00e80b1051e017405e91c709ee106414b80dd0d121a3c3658757057217a417f84008833175c12b88d5118a2304469832505fe06b414c921c880324dc27584f708310f46165810504ee15842b185dd005a18cc23e840107a24a2a04ac0951dbd1006082815304ee158423e86330aba158c0f2830f05b60b2c17082e301be03e419885dd005a116423c8edf012a0eec29285a70802126e96b828e88f314fc76f427783ca091418782db05960b8417180df020a054c07c8949248e18e423085a10b2a17bc301827711aa231c46085b70b0214a429f820123d20eb423a88cd01623ed41f58479119509de18786390c0617bc2ca85a1248e11840f2824505b60b2c17082e301be04140a980f904ee24344a285810a5214ec29f820123d224fc1d685b308ea24f40588fb508f2) (ReplayFast.packedGroup 6 0x1dba2a6c7f3032a065c4084227844e20da29fc6510c96219a20cc41900e214fc2a0c65110bd14fe20c84b709d607dc3a844b780e21276328865310c51066142827900e20d0420c849d096e187c586832315d112de588832315d912760db847e88330d0420c861f162206fc520447f803e00947474419961a06fc51f43c78bb60c062948a610c3d0a1618082850bb60d04558861e850b0f1c18083e900e20a1474084018ca62172142c285078e0c041f4852900e20d1c1a18401005a15e471e84190fda215c27c88350c3e0d041a185e1163a0d844244419853e192442a885b0b5a1274377440187520e6c2a3853f10b90a161e3830100e214e414283010a8212fc1d4834700560d1474481e0878f0c041f4840100e20ea41cd83450fc20f1c20c8f2d0bba3a042fd854711c23aea1e3c401060214f44154301880201c42a684b70a7601c42a684b708fe0c0429f88650c8a218a180c54d00e2100425b830109de00b42ee83c68a9b100403887e10ca21fba29fc64f0c92219c29e88608a7720bc272c64d105912de1d4839b09ee13cc2a14401880211e40fb847f87520e6c2a484ef0ea111e61d4802b08eb0b3c239c2e303c110661d4839b09ee13cc2a3440188021fac29e85390fb61f9c16f819d0fb9100603887ef080219343f644018fd61fbc29483a90736138c27587e90a961f9c24e85b3096e1c443b282e105961eac3ef85f5089a186a1f4c3a9005607dc0ee43db8612078a1eac5dd0bf63c2a1e3c3a90736187c0fb854a81bf037c0bc82f684f301c42bf827912be0f8213cc3a9073607f42a485db0bba09e4430885d0c9220aa13cc2cf04f10dce11c8788864b15346f584991b250c0642f885d0c9e20aa16cc85f0c9a2172142c8610c92217213cc3a9005607cc0f0422780be1e920c2c1391ffd01c61a18d3f030a34540388c39068234cc6a4849506ee00e4041818500de0e9c1cd8347068a42e479f83d7021e354456983c682cb0a4c99187630d7209a20b0c6c1099503f60278fd880e301c46a4409385b20782039d017104501c61a08d33194201c46928073206e07fc0498343256205945f8803501fa1b6c3718e470cda3ba40b08ffc82cb01c46928073206e07fc0498165060203f20b2c48f074e0e8436d86e31112391c3368c07209205848eb40fd80e23494039903703fe0d0c95883a9073603f2049c343256206141d4839b179e324401a809301fb19641a74093830a0d0c6d283a707420cb44448dba80e701c469280730682007c1a18093015207ec88683d5256248a46ac409380e20dca039c185196a06141a18da5009e0a140388d25075200ac0f881dd0406428a038c185068201c46cd828502ca06141a080711b360d0c6d2802b23ee1bdc7238cb5009e21d40514071868234cc1a180fd00e2384c192922880e3007c8b9807301fa08842c0854f06ee47dc37b86e50dfa1ac41d4839b0056007c0388227125a02641d3802903ca024c16580bd0456042c10189290992139422f87b719d2044c65340998736007c04d82e1013101c603983770736007c038809b01321e0c17384ed09f21dfc3c281990ef101c607e822106ee061405a827907b61f8c038816b0f390f6e8fb86f71c8e0ddc1128e4b245233c213cc221030a0e4c05a4227904213b427c84e509ea209c3f08829105a1d4c38d40fd803e0d0c98f8ff1024234fc8fb8d511a0603f46504073830a01bc0398ad3124901ce0c2834107b601cc6cd8165a45236fa039c3db106608840c283a900561e2405a807500e61fac3d0815d012620041138d5d105505761cd801f0052027c3de815d02ca1f4441582cb04f24e2a1edc341050a0c9419c812d07ab12546fa43398736007c8b14325850a0e6c00f834306ee458c09684951c190a160c28341068636941bb8d9a830b06141f48343050a0c941ed833919b60f546928ce1014e2e741f9c03523650fa61a18185050a0c941ed833918450f6e95880a718f60ddc638433987aa0c94142818507520e6c1d0834307d20fcc19c8a85150e31c40588c8f07b600ec914834f069a323425383d70af23b042a185fb1e1616fc7c1433986720f54692818507e60a14914803b014e10048d38c0a88031004142803b030a029c1f983e907aa34946068415837e0bf2200c28500760ea41cd83a10af23f5c36d86c687e70fa41ea8d25064a0a140c283a907420d0c7028c7b1c4a029c5fd803520aa06fc711857910d90fa61ea8d25123e0f546928325050a061419c87611c8e1bdc8fb8bfb014e31ea1eac325050a06141cd8343015602b463d92b11712308c1ed8035069e129c734900719190c966a4828506724dec087832507ae02245688ad307360d1c1ea8d030ed2221a1eac39b005247346aa908d090e0a521e3d16d08b90c961bb8039217106161a083d5166206141308d25064a37ec2bf83e0864b0d041ea8def064a0fa45f383c718ca00c497d43e9830a3d5c69243e187520e6c0fe892087ab0f540c28d25064a1b6400f83e1098a30e21f0c1851a4a0e6c00f9025030a34941ea83250db232341a18d250db231c461191c107b70d0c63883a707420cb44448c8887ab06146928343078e31ec36c8f5725610f1e0c283739a4a0e6c00f9024830b3524192818506e62eca19cc3431a7d06161a18d3f050a00d419287830ee20ce402487891db2))) (q (q (ReplayFast.packedGroup 6 0x89c321885e844f13d4275849d10a618b403d83a7003e00941d08343106e0d2c42184e309ee104420288590fde01f4113884b08f6119c1b08bec893b190c038444f9e160b2430542e9869620820b5c071063a05ac31682e887d320dc1b9c8430696214a0b5c07102d6127217dce89103d05ae25b837300e2150425b886709c62164429807b068e0d1427b84f50fde20dc1a588430822170c3d28e8902d6207c0d585d705f6095c20887a5053a017c202884b0186393c2da43198b86166a175c83910aa0d2c42242d18f9e0d2c3e5429783ce44c204dc343107e20cc227809b1a6d09de427834b107d026e1bc8baa81270d041a285d107d501ee04d8093021e0a5c168807b05e60afc13b42e98a7e20c4321882e854b0a9441542d18b460b42149c2931e590b4603d8071013614ec038809b093909e61d4802b0b1908de2ee85fb005a3c2a04dc09b0126043c1cd8341003e08dc049810f074e00a485942778682043c1cd801f046f458c13b409b868e0d041a28ab3013507161d4802b05d20782049c093038a0ea401582d0812708dc0388279093a09e411b8071080201c411b827901260a4c2ee82af868e0d1415742938ca6192c4324279852609e2152c64b10c10a4e2ed8093038a0d1c1a0834502560a9213cc2790526205c1f48560852712dc11b4279846e024c13c807105260d1c1a082eb24ee194c42842eb868e0d142ed83db055e213a149c23700e20a4c32888528527024c13c83a707360d1c1a08293098d08de0498279074e0e6c1a38341046e131c2e382938b9a115211bc09300f601c41a38345104e160c0168237105e0a4c3f084f7105a191c41885dd22d90a4e03d8827046e20bc13c83411a5e071417682930a9908de13c83410b0634bc0e2807b00e214b43fb8595105a1904418823705d61f8211bc1c5075200ac11b82d503c60c642b181ae8b2b01ec13c8583038a0bac27b87e085d70d042cf8d2e85270bac173882f0a5a1fda049c1c505260ea403d8595012620ba2cac27900f616ac1ed88270b5a1f840cc81970b2916b627b882a8b5701ec2d0c4e500e1167e29681990b2b1fdc173880c8b0701ec41542d185ce0b42149c293096f1944038429387520a4c0e2809385da00ac0494293852612da181c347068206540cb881710a6173c2634293838a0a4c18182e707d2205c13c83db10a615860cc87ee8833170c1f543db868e0d041ed43e989ee217a1b9c4eb10bd0c0e0e28279068e0d041b9830307b717042634373875200ac16843038526214c40282b3833a205a149c1c504f20ea401585bf0c56180417681e0838b07143d883730b461efa0e2c3730f7e0acc03d87b504f20d041a28293038a1f042df83eb0c5642bc3dc86010f8616f413487b306061ad20e2c2b304f201c41a081c486e701ec3da830b8ca601c2159c07b0f6a01c41a38345052e0acc3df86490f861ef42ee82ae85670a5c1a383450bb61ef4157c02d22d90a967ef916c852f0e9c1cd845a850b191c42e427b8f7a218440d87d10f4203d4060846b117505761d385c30565026e558916c80f7057403d8285013605e43c4409b875200ac185809b074e00a413d810702e61e22142c15d02b601ec1d3802905b60b8416582e310261ef4085881b10be16dc13d809902e605ec3e887a1052e0a9213dc7bd074e0e6c1a0845b04ed05761d4802b04f6077403d815d04621e2213dc15d00f60dca119c2390551071669586131a5d057603d83a7068200a40e282e10596042c1198337055e1ef435b83410f4205746834233875200ac49341c5803e00ac03d83a9073624b41d483410056078416682bf0ac101ee1d4839b0056007c03d892d03ea01ee142807b068201c41d38029038a0b8416582e302161adc3e087bf0c821f0c05e8418838b01ec1ed82a304f609e41428233005a01c41f48803038a2014320915f100d07161a38341068a0b948b681c50f5d0f6e03d8233074e00a42cf82e10596042c0598418850b01ec1d4802b05620a8c142823b03b90a1603d82b105460ea401583db066d01ee14284f509ee01ec2c181f50b2901ee00f802500f605ec03e45838b2a0a1411d84eb09ee0b6c2c180b10ef1160e05885830f09165613c82850bb613d427b809b005a0e9c1cd83470682007c012802906660fa43ed87f90efa05e40b9817b0f5e041c3cb807d00be2dec5cf81150ed22f7a142c279005a165404d8285066616841f4c34107d11686195809b00e20d1c1a083450052200c3d786470c9a201c40285dd213e45b48e682768b3f0ea48e2409b8736007c04d4595847609e4038858105960b8c1d4802b0b1216362b181e28abb1f0432687be88330d0435b877487d34cfc628423384760ea4015823303b90aa615481dc859f01c41d4802b03ba07841548563059e0ac42c4427784ee30aa185c2cf03c10a161d4802b269509e620c8279068a15740168579050a0fa4185821f03ee1634145875105823aea2c6c3a9005607dc0f045898b12191c32688668b13218c32188648b0b0b240f042858aba1064142853d0a720b7c2a6458383321dfa2aec3a9073615740fb85488ac31adc3de455d8aba158204dc09f02f2026a2b0c41905be0a14400819510251576171841983ee10643fb8285105601c41d4802b03c215740cb88268abb0d1c1a284eb0a7212fc416882f1d12) (ReplayFast.packedGroup 6 0x2f40388265050909ce139827d066d099613280bd0802089a159c20b055f00e47f24265817a0c3c13280bd00ee0abc0bd807700e20a1412280b4855f0acc15d85c906820d141f589a3057602f403882af050b0a14430426584ca0b6403b430f852601c2132c2b3057617241a3834504ca0d048b683ea84cb0aec016825f04c90b662ef939713450b2616484190fad0b2623584670f990aee05e8226856702f41138177017a0bac2b083a900560acc23a80728567192403840dd9d164a9a05ec0bd01ba0462153cf330a0d08de11b807084d30d1c1a2847881bb037405e817704d214fc13b42918342160a134c25f017a09961d4802b00e211cc11b40dd817a177406e85fb08fe0994148881284cb02f442e41958ad2077208cc2d900e10376035885f017b177403b802d04d20c3c122894900e201ac15985410f4a02f440b82a7059211fc750881f0bde056c0b981790faa1f0406080f5057603743688489023102f603b802d0a8202f41d4802b01be181c25b40df84ca01dc05e806b100a037c0ca87ee856709a40358077017a0d2c4028853056601dc05e83a9005616121a5c07704d202f414fc3a900563a040ee4269805a05dc03b816b1d020f5429f85410b52172c2b08073053e09a4407883b101206743fd823d0a7a16042a7855f107a06b491b8ebe84d305dc14f85a9069614e42f4874d1d3609a22c6d04b1ce648522c1c7b906961eea2a0c5c707a90c2e016854082ef20cc01681770b060c2c2a0c54102d50c2e0bb8821061620d22c1c8211072192c038417780ee160c0bb858d061e2524419802d07aa17242df841c8b1b160c1a38345107220cc01680710c8e20d42ed85bf0b4e18041d4802b08e508c604f80b282ef05dc03b41678462059a0bbc23102ee01da2c1c06b106d0cde1308221066d10062e384008ac3210441a834b10a114e62e385cb10210d861b08be888f309742e585a680ef01dc0384401868e0d0429c84c680ef11e403b85610f0108de200882a80ef01dc2df84790f0201dc3258789046e1e3a2b0c6530f15157641284671061139627287f088f311e403b454d86820d141f545418b7e0f52296c5c90a5914fe2e483d48a770de45fa452d86820d1422983ea89cb139423587c489cb1184233844f0fc91366223839688ff0d1c1a2825d2629113e1a2834301a2100a0b5c16b00d620ba113c06b044e219a224c1391d91032606488b6883311a442644098756424214cc51d05310c6601a911c85d3080448b42698b7a09a20d9c5dd03650b3e1588ea085470ec483e4295877e1362035c60d00d508ee00e8fb683a7096c81641a983a649420a9c0352241026e1cf903a81330cf492540778f1a01ae04c807100d60b642c4809b00ee0ea40158153059e0c540f0415380e201ac326878a8133026c038806b05b201dc1d3839b00520b840a9855d08b60264165810b034105de1d4802b02cf08e40ee40d78a9a1f9c3ee819d0fb501ae04d82b100ee089c03588611d42035c11f878881af026c06b822700d621840b3881302ba0b8440081950fd5059e1a283470b863a241d4802b05b6078206bc06b01ae20cc03b809b0562089c4308ea10bb6088413083e107b609dc03d40d78826103c03580d70b46204a06bc06b0b6e20fc3d0844902ce1aec38184092236211a035c09b00ee089c03883a707360e8406b817700d6103c2048455108a11ec2248d0d0922352a0bbc2b11d42091427a878281af026c158837501ae05dc275802d0bb6026c113807b07520e9c17588190b86113a0bbc09b00ee0a8c1d4802b20b23a8206bc09b056201dc275822709ee035c0cc88551d42065411d87fc81af1fc475082450ef1026e0b5809b101a035c41584eb104e13dc0cc87e081af05ac2d040cb827a33d204dc16b00e213940b5882b00f613ac27a831902ee209a03bc22702d60e9c1cd8343019601dc418882b09c620a4067879b01361ed40c0845b089a183c41284f709ea11fc3f0882100be035a0bbc2e91045026e0b580cb00ee04ac04d40cf89d6209c03d841110460d2c2098820813720ac275882700f6033c411834b09ea208203bc32b066605dc03b809b05c21dda04dc02d0f7a1134561407780ee026c17080cb02ba0b2c2758333044e0ea401581e303ee13d403d915f05d505de1d3839b0256116a04dc09b0195033e1a083450831026e2758227075200ac0f082c90a5a201c40c819d10a901de1d483a7073600ac03b81e1059a116c1d4839b0a92032c1ed88010f7a213c226889280ef032c1d3839b05960b8422d815d013601dc01483a70216206c0bb87bc80ef176c00f802502e205cc06784fb00ed05de41f8ea90fa1026e06582e1074e0e6c22d822710c2176c04d85eb1e1618cc3de844d052a350204dc7890196089c430863d06660b8416d815d074e0e6c22d816b00f60e840b9894908fa06a4204809a819701c4326816b075200ac41680cb05b61612065c815019605dc0b387a282ef01c416c816b105a089c43283a7073600a40b881770fa6041c3df845b089a14b4753881c8a5b0ea4015852c819701c40b5882d044e219416c83a900561ad436580cb0f4605c40bb87d30f7e223c40e852d8c0e0b2c25bd34903b9032e11388650686032c06080c30fa6183c42440cb902a056c065422780e218b41138588893b0a9c748422780e2)) (q (ReplayFast.packedGroup 6 0x65c0cc89a4848311a485d4233810a00cc1bd833d0df21bdc72386e51c9641248ea90bb229608342a9820f018e07041cb8575046508fe042803300920dec19e86f90dee1bec72386e50cd6392c82491d5217601940d68305018e070434386c90d3a1ca4265849f072e433421281428463124c6cd417b9a12072c019804906f601bc7a28f3d22961bdc37d81bb038219ac031823102f608e457e8db126ee2a3211cc1ff054505ee2be854f06f61b9485d80c31c8e06dc0bd8d9703fe0ee44cb85171952392c1138fd7040617ec1e082379cee0922118c37b1e7a1bdc37290bb00921bec33580630186391c37c8f450bae0cf41188fb119622be46d88dbd010a392c8248553041e43341cb82338d0e10949ac423186f63cf437b86e52176012437d866b00c6030c72386f91e8a175c8a5833d046608c411b83b90afe3f242538ed915ce32a40428e4b0aa6083c1cb90cd04e2108c924423795f232c406d8e4b209217c434442339b2636c476c83b925c508c60bd8d98844f012472386e5014649148ea42119f62072a0f1c4931b81072e68291b51a110716260835c832b36542468d9a830b12cc76c417ba4ae3b620bcd23500e105de2498d2482df0114019821082db4b5476c416b83f20a8a0b4c1e71dad059e2128cf482bb124c6d2411987823c0a085c25904b6195207ac13d022a3ffa06fc5cd1e4103760fa8e7081af142c4d44003809e40540019000819f10e48de40bd803e3ca49b1863a813f0dec72c4095810621bc86b4093822201ee7d6927880ef0afc08e91f303c501d628586b30a6101ce33886a280e33c2467a406b822e0612012c5e10481007e03d801f004a05aa015c0350b3100a61e288af217100960358025003e00a4431840f003e042a014c0250bc602f401484f9005613b4049801f0fde214c0cc8816805700941f285e3003e0e9c1cd845b05ba205c0148347068a01c42c48e8901bd00a62f1801f02310096012801f00e60462012c025003e01dc1d4802b02ce01ac4218077074e0d1c1a28029059e05e40b992710f82041c3ea844b19fe17ac07a82fa80e7009400f8077074e0254035807309d613d41f4407380d6007c1d4839b017a13e4276854b0fde0c0c4024025844e007e0128075003e033c038401f85ca035c0398075004a0e9c1cd801f00e20a1415285db0b7e0b8c1398f0b081e027c22b82390f79035e01284f500e601d403b839b003e01c414982e3048a08c2039c33900ea009403b807100e605ec209829280e701c403a802501ba0604039828509f613c416f82e301ad01ce012807300ea03740c08077048a02c206ec07100ee05cc067c2a509ea0a4a03ac025019e13ec03b807502ba03740b4823f046d05a603b839b003e02c405a8127013d033e06e80cf0bf6009403b801f02d216fc1ea862b04c244341108393016105a606e80cf02d205741d4834700560d0c0ca84fe82d30d1c1a0927682bb0a7c06ec0cf00ee037411e858105ae09e206ec0cf0bf6009406e85bf0c560bb4207939081bb0b8c11b40cf8bba0c02039c393004b05b405e85bf0bb603747858601068605dc012815d256217bc067815b00ee01cc0b482a502f605cc13d416982ee0d0c11992b102ba033c05e807709ee13ac271816902e60b2420282d108d60baa0b4c16903021034164416980ee05bc2278343091a13942ae864b0f4e213442d805f06c101ce05e817700ee0e9c1d085f9090210140b982a509d601ca012c0bd003e00940b4807d09ee0ea41d084e90ada01dc06780ad0b7e176c06e8f0b0c0200ac1a281cb00e20a947f48f2482d303a406740dd819e02f40bb834304c203740748221005a09fc13e83a9003e00941d0807d09d215b40b4416d82ba02f408585bf019e176c0bb83430bf60f54134827d04c2037484f822101d211843bb82e3005a056c1a181810c1e211c3d085871025057605e810b0b7e033c0bb8077003e00941a1817902ea01c40ae84f309d601f415280dd07a9057603880cf00ee05b40ba8179017a042c2df8177074e007c01283a10686057403e80dd07aa120411982c9080a01ce132807282bb01c405e85bf02ee0e9c1d084f7054a0f5413e909f08fa101413b410b82d60e9c01480cf00ee05e40b9810700d6089c3ea87c1074e0e6c22d80bd068e0d140ae825d10863a24754881e819f02f403b806b019e089c0b582cf048a217a067c0cf017a01dc1d4802b05da042c15882a88217033c17680bd0b7e0ea41cd8291021617ec1858547038a114c315410b8522033c085852d019d0a4606782ed017a176c1ed88e10c3d097605e81770b7e17041b9423384660ddc1be8bec846714ec70041c5817a05dc18583db04ed042e113807102ee0bac32582e500e5033e03880cf005a09841398af1064620aa067c25d00e202f411985bf038a176c03b83a7068e007c1a280250052169c1ea8601021618841ed829105560bbc27b823d016a01f420880ce855701c41528291817a16fc0bb839b003e0b8c04f854d0521097605e83c7046702f42ed80770466089c0b582cf04e609141f0423987520e6c1d082c3034108ce0e280bd02ee01dc1a3834500d6089c0b582cf04720f6c17b83730b863a220e2c0bd00ee0ea401582ab038a089c0b58233059d071605e85db04ba0d1c1a285c50b4e18040e240cf819e099632582ea817b) (ReplayFast.packedGroup 6 0x47dc62a803b07260ddc37c86fd0dba1ac41a7857905be07946418323140608b416d819913c90b7e253854519060c8c50189af05be06744f24301a3ee00ec1dc83770df21b74363429380da12546a78d1d0476326a141c4991a49072e0368495039508d60439068839747dc37d866b1756396c68e40ef87820b22036c06d1a1101c61e0808d26e619ba036c07100da15f407781cb0722074495f803f00de4aac95680230652269a0f1c1e5039a3ce415e80230505030e16081e080db08d407780c31d8e01b40418071052642640f686750cde1ccc72390491c96080c18082ab03c50c060978ec71b664d8480e8465094e36bc3a1839f11160c5497a429399660aac656423581de0c04061406d80da03bc0618ec70526311a0bcc1d1046a084c10a84da8187030c077806d16ee2f3404181791796142c01b82ab213207b45e3866f1dd60ebc1f1841f26c105e60388fb101dd01c60bc80c3178203bc7638070855304bc1018f7c82f30aa40bc81e701de030c03792ed075e3b1c89983e31476129c26184bb1e6a45c433a8733060744d422a42a981de030c1548ec7226613045e542a981de030c18182a91b610c0e7da8ba086033ed4688401f803e24ba17dc01f11210bae00f8fd085cb007c89c42dd803e3bfa16cc01f1ff50b4600f8eec859f007c2fe42cd803e426a164c01f20650b0e00f8e5c8577007c73242b1803e0eb2155c50b010600dc0f690991dd619bc22393608553124c6df42938926313a077c0ef052605e214fc5051efe15c2149d30d1a0d0a46101916481df03bc683428383a23ce400e89a684f318a413c40ef82f20ddc36c80ee84f72a346da40ef9a2205e414f80ef0c52341c13cc27903ca44c213ccac904971be48fb40ef8496360c0f3887301dd092e01c81691a0905e60368c268243007c553407182ee3622036c06d00e2030c1db9027174101c603680711d8e01b413c80710082410467a8e79021e030c5c791a502420f1437b85230e3a430c5e4412181862f0c5c7804f00e201b48d28bc104d22f32038cd0902f201c2036c27901ba01b2038c27b1a2101b603682790396092c038406d84f2072c0388d09007a131414881fb00da04841188cf5067a0ddc6888d1302bb4c3c1e240719a123414038827b02b901c60e580711a0909ee0e5803d1f6e09e613c80a90395064e1bb833d23ee3b6437c8193002d09e697680b504df00f48b942698416428a122c03b1db1005600a83950d4e068a0aec293192205740bcc29f2452341a0aec54f1b2e0ddc24391f70dee391c372803b13764124725845f06ca3b6413782050e163afa038c24504d205740bc808500e2368c6d082790506263213ccaef0dee0f141ba82a91c7d01c6038826902f21094042827b1a2505e66558cb3196201c419e83b30e86129c0f492f682bb0914134817902ba09e4141c42500e109e604282790cf6391c37b91f71b2e02646cc42798ec209e20bcccab196632a4658833d23ee05e437b426995ea32b46d98db104d20ecc1548742848b3ed401e8ff1024233d408782831a123244155837704890aae1e286f70e3a145c68783c10af23f5a141cd0919220a7c14142a9894e0a960f48074853f0ddc6834283a1fa0a0a134c2691b3d0a4e6cf82919b26220c6d8428588763aea13dc7610cf6026468842799b32220c6de42778aa20e5a139c67f1eed09a66c98cad1b6608ee3b0907923ed072e0618ba0830b008c955417b847621c2061c0c302f634241bd8b6d184d030e0e580c3030a09660fd8f9d221906160e580c30afa05ec0198d0906f606141d9804103f6120c12c81cd059a4a1211fc03300920cf411f425980de2a447cb82c1039908fe37b810b0dee08fc37285d723a90616122803306f606120cbc5df2531030e0bd803303963424024837b067a065c222825904d23d241e293110e5e452c7a286f90dee1bec0c881bb0382175c72386e50cd642ec03180c304e6021485190490132042c32a820f079a03ec23685f3086109ce8118ca884b30dec0f29229078a443402082591951065e0bd803303963424024837b067a065c13483c526221cbc8a58f450df21bdc37d85b3095606ec0e085d70dca19ac85d8063018609cc04290a30132042c10783cd245909ce19e8178832f00cc024837b067a09a428583c522963d1437c86f70df606ec0e08197031e175c7698e470dca19ac29790bb00c6030c0bc80852146412404c80170216083c1e680fb08da17cc119843082f305e4656426984420dec57f8b0302de32ca0bdc17b1a21084685d8063071a3d020bdc1cb0afe4b1c688821102f509969798c46848b0c946cd417b82f6072c684805d015e07cc2bf803306f643a411b84a7069e310c87c867110e63daa11bc0332296225c0cb88b8844f34542468d0e82f7089c811817a844f05ec1138d10834f115c0d3873d21e23cd2113c01f039615fc0ff83b70066342412289971f52145c553861d094e09740ca837b069e21e436d81b7044e3f5c2b5823684bb32bc2468cb4848b072c0ff857f1a120dec12283c504b30214019804906f60cf437c86f70df61b7472386e5021619ac725904923aa42ec03281ad060a031c2eb81c104e21b24386872904b2154c36183cd08da0fc212ccd990e360d3a122c37b19520f14024803306f61be437d89690dba19ac2d1834f00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c1668237175e247c6ab42378a3a08da166c1b11e8e0edc29182cd046e2ebc6978d53006a06fc9be4237836204a47a38ff103f200740ee82031c9619ec33e86dd0cd60e9c14941b181120d7c029844b046e11b41d981b119fe0d8c8138d1c86c747ec5608ac51586029c73881e5021e0ecc1e286f70e860e4425384c3097644a464d80750e3a353c1b18d4a889708dc23680a7008206c4225446d846e3e240d88d1d236a2eaa11bc2371a5606c6044835f0362014a233c2b5039906c62338f890361119e11b8457892634ca229c0ab15c511460939334889f049c7f841618a1a0582218ce470dca392c22f8205093e132c3918514836302241af81b100a5101604f8b8a8363101411b8431014e06c464a4431880a324c20291b517151016044835f00a609140ad804f046e0cf420292e908620574851820b19ed10c68da8d1715562abc691848726ee347a202c237086210141e28f450dee175c7238f87155208ca218cba5083f41745d7423781120d7c0298883046d096e8248e4b08be0d9418281ad018e050c849869c848b00f40539144846f09146a6841f04b602ac11b441f84b6091401a91b31a39091612d82450156107c680823783fe00d4874834f0afe129c11b441f88460ee40ff803521d20d3c253833d049608d42849004848b096c12283f31a41091602e83490489096e12d8f5701562b8c5d7425b84b62e8c01e80a71f6e348212dc41f04b600f4053843108973edc6a644319f72108e2498d5884b708ec12d8bae883f2e2c0538ae3193910660538fb6838700d40248f3d229642e476c86f70df6070c2dc86e50cd642ec936910688270224029424581120d7c0298245192a2e2c1f98c92848b056c1228ba5080a056c48f8b0f161608cc1e24405810a08fc1e24245848a096c11d8ba284b707e41dc803b2482096a122c24523ee476c7a285d70465091612291f684b70d3c2538fa717610916042823e826f10f415840999916096c5c3405380da014c1f0806d026e014c04c840500de10cc1e08ef5082609140364413875e0f8c1c6913306ae130c00d840fa0063c5a0cdc3af033510164418499091e32240908c8c8133014c09b806d0132220c61b806f048a12641d7850b07c63b1c1c69133004a129c25d84c31e6a1154306852f0e661bf479e8b888133014c61a813700a60264202806c881b43d415d4405a35e091624c8c6481330264029813700da091424c8c8c848b101412284a704760ed48038282880b1264647433788720cda04cc06d00a60262200c48f18390f8624c848f19110f6e28e81f725990cde092829884b73ed463140998932308a029c13700a602644418135204601b4114c48f1a59066e21982dc813301b404c819b0672408c11484911a6508a681181211a59066e2a7817a813301b404c8c9c826b0edc29182cc813304841f0405380a604dc19b902300da10041ed8135076e2e9481384451a2e142c0278085067a07a4105876104524d4c8aa867b0d02066c25584b10322175476980990d62005c91c85f7231e096c3324401a04632521f4d0231a2d0f6e8118d30866f220c029c13700a60cdc19c43a1a04635a219cd0231a5d0cde03683b7066e409c222833925a10cde03683e9066e08ec1414337893238da0bdc377137647dc12291990ded014e09b83e902f60cdc029806f206e07fc1db90230afe290428e830f0a9212e479783a10785014e0fc876d016a014a19bc33700da123c1db8401047614740fc8245094e0e842a583db17b110061d083ac87d700f498f417b87d201b4200817b07a714740ff857f22f105ee1bd805d016a05ec48f83ea82f7013c1e9935d0cce391c725820302f510062228339891e0ce21f8d0231b910fa61f48c9c848b0ddc12243eba0ba345a1f4c06d07420f8624c848f19dd0f6e0fc86170786114417d43d989322e721eac57f061d0f4e82e8dca878f1be436e83a686730ce48fb43ad8932123c71a43a98c464db21d3c62904024c7c096802f1d590e861db8629025a3c6a1cdc48f17050e5615f8e47060104de0368495026d0dce0f782bf228d0d862498c8c86034124725812f040604361ec810c84373c8c0f0821d04360c020ccc2bf03de3c540f081791cad04de0cc813718610c0680d92a2826f01b424a813700da326c6a683610766409c68e83b30e86130c25d84a7072244a403781e9091e4d4c6a783731a96148c1e082c906010dce1d991f909ba148c26184bb07820b6416482b107a606cc7ac857716ca2b7410183230262419a1b1c3c105ba0b2473343619a9a220c695413780da125409b40dd816a03721aec5d70bb20d8a09bc06d19362eac6a681359e7a0dec027848f0066021419e86f70df6391c372810b0cd6392c09a813723aa42ec87085d7035a070436487290e1e0fc42c783cd26c2132a1a5c66b24850d1e00d9062868b124c632419980da12540cc4343892a01b21a0c49317cd06660cc834118610b3e1e082cf06010d0619b905d1a550cde2bf91f706ee1be436e8336867300d41bb86f90dee1bec36e86e50cd644dc1a790bb23ae12d4383433780760d3c194c4a7061f0ee428e8e628617133c86443018782439473082b085bf31745c0838d06f622b20ccc19900da0b7c24a930a85bf01b482e849503950a4e04f8ba4839712646fa419980da0a4c0e58301092a) (q (ReplayFast.packedGroup 6 0x41341f4839d0c6617e424083ed07f605340d483d1134e17b402183530839104e243907286c70c0c192d2dd172d0c0e1bd82df806249a20b0c071036230540b0807105be06c460942df9d8e06c4162d1b516e1058603881608387121c60d41618362039660d8493184501fe16f866e80e3070c0388ec706c601fc07281611b8e04846e4416181ca3b1c69785170af245c433782df1a5903967638d1706be0394076c48f00d9039653083931d8e03a44d180e50a2e15e41f940e5809e45c43378e4720923eec09782c51ad101fe1b181c300e23b1c1af816100fe2aac5888dc7213219bc7239049025e349424c806d0a460c0c16f407f86c601c40e18ec703da14a41c981b106be104c036806f016645c433a866f0d62391c8248163045a06dc952807f268a03b407281090649104e1b1816100e2070c1c980e9134645c43378e47209204bc209852305be00b418144139d8e34b20b0c36300e2070c76381ed07260d7c230816115562c4484c866f1c8e4124961812f196e01b421c811f1cfa486c05c80e921123aca0b0c04f010a153c19e835f091e01b48b880370cea19bc3588e470dca042c0519049040a0824097846906d2175c0b081bd045a0c740958eb286c701c41b181c2880b06c461543f3876a18a40958fc10a850d8e0d883628607497c1e084330a4603a41c987592342158c799830303ba008c00e807c86c73b1c6154325a2023d347204303a4be148c095818106620b2c880849a85bf0f040278e470dca028c8248203025e15c47bd8f4a858b10e408f8e7d243602e41a382c51e65088e2468c64838701c40e1822305be2f441bd8b0f1616153c0b742dfa35e44cc1c684a7098612ec6908aab213207b433a873307c60ebc01282379e6a0c0a111c23704462e9211bc3af07c646bc899838d094e130c25d8357005e08dc44d8bae846f013c0f5912f0cea19bc01287331c8e14d4051860d0b4a44b20e1c1b10a9e03e45bc8a6714d20dec0b740f9836246d45b9407186c6070c03880f91b8a148c8b8866f1c8e4124097804f0146080c3728b23164a0e4c16f8df30af208dc6f883c10ae615c431a84c9099e13541b4901b07da06ca16fc39322e219bc7239049025e013c05182030dca2c8c0d88529077608dc6f883c11efa0ac46fa843b08e20c9407481b30b2e105a11bc48d1be903e67da82371bb642643378aab06be0b7c6ec8d25093203e4074806c85bf12346924237a2e219bc723804f0146080c9319049025e0e4401f81b1046e496c89280f904ce039407480b30c6a402207cce47209204bc92d83c1009e028c101803f224a099c16f86350c660f7c0bf81011eb2468407c4237846e352a16fc39105bd08de8b8866f1c8e0d7c961806d01d2013c05182031f760e4424689a316c235fc2918525046e040416fd143252e0b7a1b1c0710386121c22b83631f6a108a1b1c3630406392c1d3c67b0ce242621b1c35f092a01b4249836281f3133c2528f33004603e21b1c39101d2268c29192af0a4a0d8c6aa4237888608da16fc391007e450c1ab841d09be4dfa0e1c1c305bd0d8e1e08391007e013c074904d07d20e74319888b08f604bc0a5814d03520fb41e890490bda19f420e86e706a70d4c93f836885bf06c461842a99e660d1a0d9c47d083617ac0d94267809e391c37280a3055241220e1c493036230e20bfc39d08763d643a1400583d21bcc3648267096206f4002407182fe2e8c0e1817f074e298402782df149e2f7c5ff9171006e079c1d884c10a2e15e433785431c8e1b94051904904061494038837506aa0d642e483df020200743008f2480e301c41b2846917f90b7e1d3817f03860b7c249837514c2302c1b183c78af2145c1d884c112ce0d541ac85c9003a0c2c16792e085bf499c1e241c3878e05fe0e1817f021e3d0a0bfc1c300620dec1d381b101620d7c16f82231bb6371415181e502fd0b7e0bb822380620dec8a48f3d1dae1bdc11190da83870e9c0d880b107e631fc2bc82de82770dec027833d21c600cc0df86690cce42042438e470dca070c0518367217604ec11a8205093e10c4265858b24921c9a1f9c35f00a6056c042854f047e3cf21f8c0e307d304044d5417f9df24ae4338817f00d90e9e1d392ea82c31b94027833d08ca11a409f86f502c20da21e3c1b116e50e9e1bd83a7006249a45548aad03da17921d3c1b1236a30a21d0c62912a50b367ce9028836302241af8053048a0b340d8837706f62e921b1c37706f60d0219cc3b3024e3fd2180c4c117350b36044835f08a2014a149c11b015639e212dcf57175d08de163830082930b1c0a441c39c8e1b9412d41b19e120a4c0d8418f802e063c0c8872e836306c41af806d02520edc83081c303620fa4441823705270d7c0ad8412846f0d7c03681b1046e1aac1a481c307e21aac7a39364846f0d7c03681c3036208dc0d8812903860edc16690611a4108de6978fed1a2d070e1af84130362408c0d88f4702b6111411b83c50df619ac0e18292846f08dc0d88f4711062e9211bc1b1046e0ce41a483a103620d8c19cc23703623d1c19c8bbf07e635a219cc1b1025208dc19c8ff103f20b340178ac70af206fc65186791ad50ce60d882371e8e0b345da4237836208dc1a4833906c73d1c1109364859b06c41e391f6846f06c47a38237080a19ac85242378362) (ReplayFast.packedGroup 6 0x121c0e081910496005c05f83cb0e0103ee0c48079036203ec0cc8c7d0926322207dc0fb00e30624079807104420214019804906f60cf47a28f3d0bae1bdc085816e81f701e403881b101f605ec0d891af044503ee0c4808501e600cc024837b06be01e4029815b03620cf40d68c8514f629fc91083c52146453437c86f7041e08340e08e470dca412485d80c704e21a7c0a180fb031d06b60c4819981e60dec79e86f70327391c37282412091062603c823682f73ec462f40f380e20d7c03c805303623d5c5b9407980e22b5c03881ad01e601e401b818906f62a9459481ed04223ec4552837b16b22d6c0bd4189835a01c40798079006e0d7c0c481ed04b601b4800849503da0e34110826103263ed401f8b5d1afa140c0f1819884b73ec412d42a781c626aa0c4c07925de062214bc4991ab509e624c8e34847f1264717418981e606b40388079047e3ec4038835f00da00dc046866f1c8e41240978e4b040609e411d85230afa3d5c1c6822104c207bc19992ab255a06240db8e43094e3dd42438a5503bd08ee29185250afa0e3411082611dee08ea13ccf5725b23d5c1558bb0847f0d7c0368f57175508ee1e081190ae218cc31a84d507e108ce7bc8570835b03cc03c81ad06f62a946958211878a0dec027803701060cf437b823f0dca042c9838232835b01c403c81ad06be0d0c7ab8340835b2f7c1af8f57039601b20c9cfb117fd03ce0388c9500f203cc01b81931f6206b4108909920e24774652421186f619bc3728367090e1324249929519dd06b62498cf1055633ca0c9c37b15360884130803716da33948738fa281f312545cb40f380e201e4860835f00da3d5c5cb8f5725b903160e8857f03e6085c7e281cd0492008c00e8309134d01e603c8071018a07b40f2806f06be01b401b80f3154a40040c980f9035a0ed41d041ad83da2cb40f18be283270ebc8d78ec707c60e345df8357003645ba07cc03720022a940f681e506be478407c4179881a407a07cc1e5165a2f8c6b481d1072645bc566801b02f24d1a079c0f3235e3272079d2c91999031603c835f00da03cc8d780c481e700dc046866f1c8e01e4037835f00da03cc1d78ec722660f8c1c684bb06ae006c07c8aa525864124097921723a6400c92d916c81f30e341d783e306ae006c89984c3094e3b1c01b808d00de0d7c0368193091e00940d680f9081e2e620d6c6730cd619bc37280490421064e1bd8ec706be0f6403640f9806e023433a873306be01b45cd8499203a3032079c07906be01b4062c4991a6501e606280f300e215fc59481e5076a04ac03c40c581e601c47d880c500e103ce03880f9071a03ca07cc07101f202da0bdc3c5229641d437b813b9c8e4b6a07cc37501e60312028c57d044209840e8803f257e0142079c22104c20d4a062c37b1eae2e9205bc037267e3b5a038c13b01f205ec09d807106be09e41538071034a08ec0ad937b2262013c01c808306ee0cf48f391f71376064c25684b50dee0f2c72386e51c96412422f81ad018a0c1407985d7016e195c39485910d363afc214814284f30ddc13c423b8276324a0bdc07102760ddc32d8d20827701c411d813b036205ec607423b80e204ec11d82378362303a09dc29700e1026601c816880e3026403880f9836230a2038c09900e2348c04c813b01f20d7c11b82a780da125468e42379a3a121c11b8037078a1be433890711a3e4a4467b423786f62e8a07cc0f9027602647da8d210556347209dc13b01f2026489991af094e34840f6872f174504ee76380f99a2e026604c9171027619bc723876101f232520b0c48d19a104ee07c80711a6103e604c807101f204ec763813b22e2079c01b8ed706ea19d4399889b25fe29841af83e3226646bc01284c309763cd47ae812b25a201b209dd1710cde391c3b081611f6a04ec67284931f6a33c209dc1e7006e3b5c1ba91710cea1ccc80e84a7247219bc389850b05563ed472387610d62079c09d8ce882c345c43378e470ec2226c192413b8b021944321822d1ea6155207cc09900e245c433a873303ce226c07c8ec7027646bc604413b94b2295c1d783e32266129c26184bb046d03e66a7809f8926356a04cc07106be014c04c809f0362318c07c8c61036229b4535835f23d20f0c00f40f983d2142c0d8835f182a4cec3b0820b0d024554358822b0c96319204fc0991d8e03e204cc40500e206c41538099190231fc60d87611f6a19f45c0866b013d02661af805302b601c40d880991f6a0d8204cc1b1058a06c4027809904d20dec0b04099836204ec04c42a7836230c424981b1184607a4249833d010a013c153850b1cbe19ec76984d90a650a9e0d88c8e82c3124c5c4407182c201c464a41a9894e0a9a0b0c16100e206a4649838d075e0f8c1ab802f226612ec26184a71d8e0c0c44d830086c70e341a9c3e3226612ec26180251e6a04ac7ae4303a25e07ac18186750e66009429a860d08aa28b479a41a982c201c40d48353197a29841c684871982145c2bc900d076213044b383e706b2007418582cf197d0d4e038816106a606a47da8ce5092633c21a9c07102c206a41a9889b14c20e3424983c718150d4e44d8b96835306a40bb8cbc83530d7c1b181a9218201b20d4c1a91532124c55141a9a132104c33786e522a2338c1e0838d01d2268c01f91250a4a))) (q (q (ReplayFast.packedGroup 6 0x15e428b896d006e145c02980c5250602c409081e503ce37545ea8cbb00ca358415f81e1004640e2032c04501ea0192090c57903ee225a032d1bb1bad014e029806501c203145d3405380a614a453080e10066083c0328a73182e086c3a28c53037e438c3338e47024231ac889913b1876075c036421b86fa46bc62c420f80a6019410d91af01c2145c2bc820f091a37a2107c3b5041d086e070805300ca086c09091af1bc5086e2bc83b50a2e083e1be88bc80cb014c1df85170af2134c4d88eab05c9014e0628053041e086c0328a4f077e14a453085171e1e15e426982031d5608e41ba829506de43741478b97008617b40518ae50cf6073c338917117ad08e69aa8bdf006e1b640b48bd680cb0194107821b00a608e4125848d26aa37d2125cf0f04060b0a11cc21b00a6092c107821b00a60df49948cbd04723f1a125d3551991086e125820f00a6031410d82cf090e3c3c101830122e219bc723823901450c068dd8bd8859f46ec162c4871731092e2438065841e014c10d8f0f26aa080c032837d04960b0e75a887f061901961628eb50cf619c4032424ba3760b0c1258cbe858b46ec66542c3997e4d7411cc0432071083e02980c5041e2e040198c1b008a3c3c2bc935504063174051837d0cf619f436e866b069e3fcc870420f80a6086c11c820f090e46ec60e420f808a121c9aa8f0f0406083c051837d0cfa19ac8dd935d18ad08e606280532376121c5c1421ba506014a038d03900ae01c2107c48702a746ec62f4071a01638ec2f68ae480a703840388c2d1a6e45c4339866b018a038407f805306fa438c2498cda80a70384243852914c2124c6f4857900a634e207fc49317e101c606280e1185a01c45f58dcd1f624ca46f04071818a0384616807101fe06941078bd319722c546af823902a64ad2107d0df0db103fe06280e1185a03fc2948a61041e038410d82ab892637a210dc5171f5d083e6e18dcf0af2014a07fc0e101fe121c5f593291b9901c607080711a321b641be80e1174d01c6070851701fe083c6e180711b9d083e0708fb11a4d03fe07080ff090e373207fc0e1090e03fa0d8c04500d503fe7d88de0818b1d240d980c5007a4c7c06281b10a52298407f91f900d903fe1dc85790a2e0f0487282b10876080413940c581c2325c0d880e100da14a45308fb50af2145c1c982ab018a02cc0fb917905860f04872820f04360ad41629171093249bc3378d710d2203fa162cdc31b9a357c8638ec501fd0b0e0fb806d0a52298407082c303ce225a161cb171b86373c10791171abd0aae070806d0af2145c0fb9179092a31a212dc499091e384211cc4951b9906c63a485790362145c2948a61072603a44d183f2836303840d88d348367038469a41b181c206b60c48d36833339d41154189892634fa0b5c6291339030e0fb80c281e3110c84740e180923264070816b047201242298d2901c20ee40b581ff12a615ec7d485c70442098428b84b9059e129c81b8049033103860d6816b23ba03840b581fd0546012415540e181c205ac28b857b240206c40248da701e235ca070c16b0a2e15ec90081fd054601248f281b305860b14070866f031200c4838825a858b05ac19981fd0af6085c0e692ad1d323c0c2b784e11f550b0e6f583a517e50aae1558cc7074a2e52155c22104c203162bd81d107264afc06241b3998e1b641bc92868327013c0c940e18dca391c0b5857b0a2e0f04872822104c2013c7eb90491c960dd409782030ae2417c26484d5099e18d41b483ed01c606ca040c0e10101096e6b186d906f23d5c5dc416b84b605aa139c0ef1d763e9a0ebc439076a047c8468fc108b60f741f28fa70c3a169c0eb830a84e308048bc425b8af2145c4b640cb8272032a125d2650cd1078e55f8abb0b4d04ee38b9293027619ba0bdc14d0e5505ae0248d4102d6078c0bd804f0af2145c0248abf1576346c69483b105463ed4260896703ca2ea477c866f0ce6391c3358e4b040614949ae837506b20d5400e8f0d020105ee0248d1b02d601240bd8fbf175105ee024816b03c62aec55f8039009e15e428b81e722e23f9433782031c8e4124097839302f633f40d88fbb01d2350c1e0857120be092c12d84cf08e206ca0bdc1e3209204bc024816b116a0e4c55d8abf011202cc107416b809235040f18271035a15e40248d1b175205ec0b58d2882f706fc027817a84e306b401e804904e21064685427180923b0a12dc3c10561092e1e08579073a222c395847d234218cc1fa8f331d76140428384d524a9090622084431d7508de08e82988423122463d420f8a2e07dc15f821a82f70de4194817a83c7012464c41b18092342c0018cfc835b012461741999a862ea42248d0a832704c4139418f889e02d47db4189977242dc5ee417b806a415c1a7416f875e0b620a1c3471cf904de7ab806c81f7045c6a640f38a3604da03cc51d00f102f675580bd0ad901e60fb8f1480e30ec41614065a2e2345a029c4c107620e341ac801d201a0f9c28b830b059e259a024c0710312014c079808508c200cc024837b067a0d2c0318065038206ec79e8f450df21bdc2eb8e470dca042c72590492176083c2a980c1072e0f34808405386be01e4029815b01e6062407d8143036230ca0a1c37b03260dec019832d069e44dc2dc808500920cf433391d700ca) (ReplayFast.packedGroup 6 0x35542438df485cf07ac49592e085c30b840078d5505ce1d241838c1918e64d0463c4307867607a488286750cde1ccc18390211c350c1e210840b0696351a173cc5b1bd610848b8866f198e0d2c3a48dec85ab0b541a542e1801e35540588c7b1bde0e84897866f05c22fec2108083081a391c19d8ce11d6a1bd410185091ece3892170ce4701062fcc66e84131d6a3da470d41b1891e36c20b2c0310361003e6ac81651d8e0b8400780412056003c1d981651eca129c18380a71a923554152c749090e123c6d98af5054a32b2170cd491aaa01242438d3685ab1d6c237904482cb003c6a48d55086202d42438e711cf20bb417382e105aa22fc45088ab114a16dc0b2443188a2003a211c0491859005600a9367080e108c7b2435b80923b1c634400f9aaa35240078ec706b6121c641442387320db21adc35b0837012469f4419890e38321adcec7071e121c3a48e2f07e233a2132c48f189d096e2478264801f3524007804906b6096c036435b9aaa3524007835a882b123c5e7435b870201bc24782cf16120ebc81583e305fe0a561a084bb04aa4c5a0d9c4870365003e6a48d5506b62e240f4804918e22a1c5428381090e320c81591b107c60bfc00c801d187e129c215800f191e0efc14a810906de038c26f841c86b735240248d3f1a9235545d9838103d63b3433a873306b60ebc81583e305fe006401284a72072407429a8b6f0c1a0d0422a435b890e0e045b28b61037e39b41018ce907e22254717430787660c1a00ad1a9073200fc1c2931906b5003e0df8033002a003a209ce47081a3e1c66e440d8a161e1c2ba400fa03a41440078730843715c410d8e928817020c66f8fd522e110160248dcf0e924dc46ef43ff83d624aa1fed37107ef332c1f88df687e737e41be8c0687e3057c0db820b03d622a42538501099228c439c873f0ce21a0c3b540bd89a60efc29180bc87db07a4259807487a3082c51843078e864d9c8d4429b87e237c20d5c1eb0a16082c454815f1cbe1d6c3b090450536155c0d5913f00960c1c360432da08a0ca634182f0862b00e40f59233225d075e01a81d68533260c0d782ce84830ed401c9105216a07940878545242245f2108c315138906be1948d43065209041088299065a260c31781af040621c400e844e835f014c5718201024e029c8cf848913aa2fcc35e81bf035e267a108c98305320cb4317832900a6084460c81e703ee271431e918721fd08461e8832d05320ca4108813f841618bc0d281e722e2472415786750cde06f40dc86b10e26391c115887d0ab2411418f85d7093e133409f86c087a30a64196832918b6331c1059171164214a4530866f1c8e3f840788d62865b0ca41208d1a85330a64194c983091a0cb41e88ccb0076012466a90cf06522e621e8c3d100a60cb424683b11dca3ee41f68493078a0fc61be8bfc87db1bdc7238f8717590f46120827a86530df41948ed8865b260c19643cd825618a41da91f507e50f1e0958354865b0904029832d091a0ec41e3849319c50f1e13d8c330092082c02981e7092647248b8892b1c0e06dc33a8bfd05ca1ac400e822b0c9607dc061863713890ec62498e2881e307dc078424188a609020b6c37d02d90a8e34a8ef88533014c6a3417983e605e2120c241076a18a409581fd266509067ab83c707620902078c11d01e20a62120c1fd044209841518abf21aa08dc1208fc8878f34a41d8c32d03fa0ec41e392e100760124029837d078a3b6437d84a70a8a3abc1e68c1d18d64b9c1c389ae879b0df41e286fb009218bc50789c525ce0e1c60b43c7a6524b821d8c053076232042438c868763014c9948bb0875333bc2438ce8874300c401c8bdc865b124c2468df0844b22344558225113d083e1968dff091238020c9c445041d044e089819282ff10f40bf4397870e22ca1bdc3ad240d0dde02b8fa480a30e4402840df8bc2037a1b3c43b07fd030e29380c282e30ed41d440c982e203221b0c5e107a10d561c3896e86a743cc4d5434b810a26320efd2af03bd0ae61d782b8868f0e1c4b8401f92be007a1a0c38308690bc604282f086233a64188856e865b124c2468e06861b319c185c49318d10c260368d9c860731ac2468c6685cb01541c48e8c859f0b9416182cf259e36a2099c133199636540988d668267032c654813319450c0602a8239071209c217bc03500722dca17ac3bf052a0dac13842e581c238746d642cf892212246d342c389322a342468dae85470a8c64c804517510a8e6178c990072350c67e80f51a8109ee13d84890926375a13dcdd9091a3752139c40b091e48c2138d00b07fa0a3a11cc5e12405086e18d83170ae50846639821118e906ce2478bc681c347e413d405381c2014c0d940c585ee127417a40538a2e0314029857904e1038602982010a5229841dc8f5f01c2086a062c52914c2014c10080e10189083e24a920881c30ee428b83c1056210ec2bc90e504e5031606280e1041e08e45d3420f81c208e4107824b9c0e1234706420f8472014c10080e10546092c243820f19a9092e22983428473014c1dc8f5f04370efc28b857909a64d42107c0331b9e10546f141d786fa3b62090ce710906046c05a4065892a48ea029c0530366014c0328a750af20efc28b84d31d56439481c83870046402c7cc85ed07ee13f40618eba80cb)) (q (ReplayFast.packedGroup 6 0x36419441999a8a036603f833900fe3b1c0cc81a501b2083e821827a833306940cc80d90092124c6e6419981b2346a0afc049061503660af807f1d8e03640d281992086124c2468c7c833306940af807f01b2124c1ad415f80fe03640d28ec701d2124c2468199244a410c0db8ce302be1d247144199a2e219bc72386750e261ac40248ec7071e03a459d8b35166e334c70382a90782148c29283e902fe18cc24092bd0ae503660f481a500fe056c074838f1d8e066448189af1a820e3c02e8613141a0bb417182d71296280c4f9831f01b230bc34481150d960ada0ccc07f03323b1c6a04199834a07a403f861301d20d240ad805d06fe1bb434786e90d96017406c88e912120bb417182d711a2240447d831f185e045415b407f848a01fc0cc820f009237440d2904305e712346ee420f8332345c03f81a50332083c0248c532086123462b420f80fe06940cc80490926123420290431b9a07b4259812b04490666107807f034a01240cc8c6d208612346424199841e01fc0d2832920861d240cc848d19d506668218493091a389c718812b03ce45c410586750cde1ac472381992089083e10782f300fe06940248c592086123462f42f380fe083c0d2839305c2410c3a4848d07ed083e107807f034a0bcc3a4904305fa123460e42fda086123453d82f587da321a179c20f084601fa107c1a500fe12340f591050ce61b7c33a87330726083c821874907fa266c1d8420f834a01fc0f591050ce61b7c33a87330092124c107899b19a5083e1c980e903d601fc0d283f1220a19cc36f86750e660124249899b02130e4c4d183bb166e083c70580ef20960f5c16d8353031a042203fcd1b048a01fa052c439014a1cea0d4c4b3044901fe64c8d4500fe06946179043010a07ac17a812b03520bcc6a18d2919fa0cec88282250856429c33741a9871203a44d1812b00aa10e456591df01720bcc306927123c60e648628d2903d606a411240a5825e0afc17e80a485eb07ac02a82f30c262d345a48deb220a19d433786b10e26391c0d590391c3501fe6a28c2f05ea07ac180812b05e6183478d839f1a5234d4132807f22090c060d282f30c26350217acd4505ea0c046a18c2f1a8234a469a8cfd05e607ac095833b060e0892180c2f5023a30bc6a08d2903d6099421c852306010c1e027852b1ee50c066178d3503d60abc15f82fd840608ba17ac1a51a8a184c179cc2f1a5212cc18a407d841645c4736866f036e391c03e80431cbd0aa659c82a885b7107420b85ed07f60d848808f4d051e3ccc00e8e38834b35240d282d1a086106a165d04318e10aa60d58e0a812f0cf404b42818a164c0a132cd471a6a32641598d28834b003c7dc81a4837301246374091806e02420d2c00f1f6a09941c481a501d2268c007852914c20f320d2c2651a4a003c61c80531a9205061af8307009706946ad8d550676020c8b8827f0cea19bc0de81b9090e1c4c7238b6319d2397c822820b00960504232846b0d921b0c2ad87290a2109fe8e483a884d7337c6bc8e1b25ca387a132c00f0a52352453080491c222d1c1e68418811f4194047426380923462007c00f1a4900567d08055070a005212fc5df06e10896346910482a3331444e8de680531ac43898e470355003e014800f1a65050e0a88133110903260a1873a80eb10ac09e832c805300a46788d49005203240248075044a0edc6058e1315be02f471b42259a9200a40648c0b191a0df40228fc683ab00d417e40c9805233c46a4802900ea3554064848f1b7d050e875916e819301247a38c8d1c2645c43378e4707161d2471b80e9041647248228fe1036e04bc0a18d80805300a40648d490f8e2e72014c075005235240648049076e075405e87c714b60fb460641d58f8e2fc2064c029007a45cc03a40299aaa352401480c904ca07ac4958414819335240148d5504ca07ac01c808d0cea19bc247825d0d621c4c723806d160a2c1c0d5874906f500a60148d4901922e741ff8c22819300a40648d4882e7012460b40c9984601249b88cdb0e9233ca014cd491aaa01d401480b102e604ac0f48d03112e04f444281d5063a0b6c06482cb05c6419c4508869114a22fc104826283ab4a340c3815922120754112417381620afc8b788a50042095c3e3804917e20fb481c8c0c805309fc0f48049010a0cec1408029112e25ac0b9825e805304ac14080e903d20124135831d06560cc416582e320ce1164101820b07ae0f741f28f1100520dd44d18ab71e3a1da496b8399060234fa135c1e90092021419d825f84be1834681842b212a34fc3a48d5a84bf04ac7598edb050203a4024845907ae0f94014826b06ea0bcc4d1825f057a0b048c88eb1055231c426892a0855301241f88d3f05ea356a140c13d1a0509fe07491df023e10e405c8acb22de48a41ba89a30551016e140827f00b60b42194c0491a7501d66ac800f00ea0ca46fa42a5809237a203acd49065201d43e38c0280eb0ca46a48d5500ea0d2c25982a50092123c6cf434b8092433c706432987423522173c67b01490b860248d2680eb35246aa80750092106204bc3290ec101d6173800f06960b8404b8a77183621dc03a874919010b8617083a1890e35521a5c34b05ce0b846aa84870e924dc471742e785c23554007834b05ce121c04b81d717010d2e170800f060f) (ReplayFast.packedGroup 6 0x18ac293813e849312540c68b76846307bc15f82308487121c9488b8281eb147496f409f804e03d404f422f89863d647438f1d058e08ba07ac0f504ca09841c183b30082090c24a84871f12343a121c3bd05920dac7cb420f890e38ca07ac0f5041d08c628181e08437177c8ae420f892a3f3a104c495189507f608e921881eb07f413280f504c206342498487191103d6130818d01ea0816249848719dd03d6130818d0062142c199815b03da1c542498eeb20da19d433b84870c2a184422384ab0e260bc49408b69067e07bc07a41fd84ca09840c68fb1037b121c6a9418d87060ef489583f906d601640c6814d0e8e09c20d6cfb118d903d613687f4813f009c0de80f5013d06361de912b07f23d6c00c81899dc24daa07ac18d031206b40188049008a052c2498e1101ea47746b8414b871a15f413083c1042e148c877823b1e06052c10d847701d703ac930418d831a073e130804900e230b20e4cc89222630fa0dec027193e01240d68c968313062424a8d12831301240c481ad84c201c61df838106d615f426985211d5601c20c6cf8904c212546898495031a01b2077c381225238fc1d9915d01de4cba0c6c3bf00820e0c2be84d306d601c48928eaa82ff140c1de904c820707c40e682cd02060b720bdd1bb02f5009e5d2817f004e09840c680ab08a605140fd81270032007484e8399073e34bc28583330092325402291cf03ba080c10980a321461a041ba87130aae13241b78187163a038a0c6c4951a0d03c61de80f082ff34c4013817502fd05ee1df817b070e0daa0bfcd31092a4a0c036417b8afa134c1df903900e2008410c83111d5615bc1d5912682eb049c7cf4027804e0d12078c4852025017e024928318b1009e5d2826102f6125402f82310afe325401392b509262cc40788d6c804f0114199857f03fa012433786731c8e19ac75a80a10926080c0978249036e018406a92d32356009c6f481cf03920ddc598828e80bf08c469780310106142c5b681ed21323bac337844d088e435c0f787ff0ef61eb412181750fb2017c3ca417b80920aac94184931bf9042e14c8c6480f3257c0fb851d00f20afc0f080270316063410f8fe9050e09d418b82ad1f860e7431292f10a95031e8108ed52089012e00f8ec7000b012c00280c68097012c002c20f000a098c0028d1a81d30aa46694005841e001403ec04903590016002820f1a69001664c801f1f6a001403e804f22e219bc72386e51c964124101812f0b0201f4016801f072203a44d1817f1f6a00fc1e0817b224a3df423e91a10c660fd41b08f3307d23d642f68630818f007c1078339014d0016107800500ff01fc0248493090e3842002c01f1f6a01f42c0801f067230bc68d820f000a37fc70084891c090016291801f1f6a0ce41258c9922e219bc3728e470cea1a9435880370106153c1a4805d067a013c72590490216080c1048205025e01dc6a091fd1a8a06f4361837f0a1a143c1ae836508be031c26587210e5200141f78d42837b1ba438f86ed0dd60cf4372854f003e3ed48fe8d450d86143428784cb06d2176406386bf000a06f41f7822d06423882122c04918d1083e00f803f00fa0364172415f877a0b2206cc4e709de3bbc1cc8f64814f01240af8c708097007c03e8c2f071e029c71f84ef1edd007e02580d9048a03a41c9820f076a18a4095845b13460e8c00f420f9a4a083c13141a983da06a206cc2450096012403e80d91a3109160258d1a834b410c6e3413fa17a3f32025c04b072604fc0d2807d01d2268c01683c700960e4c09f81a501d2268c8f483c3003d04fe122813f1a5209163a482450092014c69d804b025609140248f47185a079c0d4424580963d1c0298245049707a40f38c76848b014c6a2812b1e8e06a461741478092325a025c245009505060248de280ff0124125404b809634ac03f804b068a01fc025814702820b820a3c04b00fe04fe3a482e0809709ac03f8049009631a4821810998fa1234641404b80fe0124135804b19a633a48218146809701fc1578109009209ac02580491a9e34dc09f90431a950abe08481a485533824897866f1c8e19d438986b1166a0aa47044109807201fc024826b0a9e014c3a48e091c1a07ac04680e90ce61b7c084426b84d601fc2498c388097014c025807e8283410c249814084d709ac029807f0092124c025c2d1009509ee0f58029011909ae03f807d01b209960248188842345c47249044834b160403e4147891a338a06cc7490b0101fe1228d29185e079c64c8d49072601fc02980d92086069445a823700f2051c1d1917722a50696882866f00a609ac09f8d4281b3014c132407f80fa16043a483bb0072079c03f8e1919ba37fc89784b30cb60abc291866f06a20dd41018e4707ae4124074812f00ee35cc09e8e1707820ac41338471082d01fe6a48d4503ce184c259906a805319d4014866e80fb01f47da807e80fb01fc03e81a5208606ba03ec07d04c6346c03ec07f1f6a01fc0d281af23d201fc7dc80d90092069403e849319a501f606c8049034a01fc0298c2d009209ec10581e722e22ca428e867506ea03a4358807d03ee08ac00e864b0422078213dc4931c15036606c8fb900fd066628e81f71ff10366617807f00a6079c132407f80fe3b1c0d2819904f6036482182b789261234713427b8332)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc74b40af80360df436c801b004e30c406080af06fa08241c3857f115903061a481330182307c2bf8299184503060ad804506fa0f140ea802b23b61bdc1508e471dd2028c18280c1041a036c34486bf090e29fa099cc0f01a300d41be90b9005601c61eb80d52345009e3e3801b80362e8c00d8d1700e2408c013407180360124013807101a2076c65c40d181a2014c02481db1ba103460ed804918a61c543378e4726f2373c247911300da46c46af4071804e006c0388c13198603448d78cc081a3012410a8cb880e301c4013801b01a246bc69040d1809209840688dcf091e0d8c03640d182660984068413380920984629815718ad01c6013801b009201c495d8cb880e3006c013804900e204cc8d78dd080e30124038804904c21c543378e471d6a080c0998b17038d04ce13081c880e34aec62940278036009c68e401b80e2006c5d24071803601c40fe412380922fba04dcb8f091e2e62038c2610036009c5d58071039204fa038c26104d9015e95d8c048037006c013805705c2408c07840578036009c13080571a5632547a88071013608a4683409b824610e43af83b7077a0fe48e181d91dea128c04d40719ea20e5c0998ee91c8e1bdc1e28195091e12641f9405f8a161a0438985550aae18b41018e6f03b9015e7c480410766015c247902b158a05fc6a54057808240ac686401b80be012402b802704c2006c0388143029f01b40a3c4991bd1050e03880af0afa05ec8dd814280e301249418de1009233140a3866f1c8e2c740a7837500e205e66f1848d0549053e87d814780a6012484c8de480e3497c21983c10afa3ad47748203025e3d2c3ac91a107ea18cc71d829f24be133c26a8eb1054d006e02f8057004e09840a7817900e201b40a3804900a634ec1f183af009215f4899838d03da130c1ab8ef9003619bc7238eb52372126410181971c220f8c2074179809201c469b414f829e085c1f183af0afa44cc0cb84c30256069a0a7c04900a601c46698e0903da012477c866f1c8e3ad47748e0d040604bc246823b1c0d017e02b81cf00bd042e2478df8816f15fc0bc405780ae009c13081811a623254057810b016e15fc0a789830395053e2bf89831b2502de05b81df029e0dd42478d2d0092349c039d01300e605520a7c375009237846f9848f029e0a6a0efc0b706ea365c0f7850b00da2b9c575803101061c540f6814f0cde19dc3ae877b1dd636542d984ab05e2123421491b68303098401380571a6234ac0c0857f0092077c14c8d3283bf40646934181992a34ac0c0810a8343086c1a341819a5e01140ad80310a162db438a81ed20da0dd433a866f1dd6129c3898e470c1a028409786d70aaa1324095833324e206040c190ed08220be411e84fc8217317460a8c630342012462c81df021631820efcc4300923164022850b091e317c1c383f90e6e4574891812f099218b4050902f0aa9042e2bf9019021506860248c5914da0d1c084c22318bd03ee0248c6c80af009c130810900ae03c407d81a100923ec466b41a181f606840248244834305cc07dc0fb034200c402284331eba043c7b58fff0cde04bc723925b1d6a080c0e3c3e3075e474c0d6d133071a071a0d0c049035903ee07d81a100922d0c1d787150cde391c75a820322660e341f191d3038f130c1ab801b003a400c7928601086d06862858433071a3d747e9810f0e6a19dc7b540fb809231bc285804914e601141d79133071a0f8c25384c323a60d5c00d801d2006071c21b40f1809234da02bc109004e015c07892bb1f623392078c02702124aec02b81df04c63ec46d880fb230a04bc09880f11af9015e95d805680e700848b7405783be098402b8263047e36ca02bc3bd031a2db41ba836b22560064011805700e5053e28580450e2a19d433787131c8e4dba039c503209a0e7411891cf20b206840a7820300e63daa0efd2bb186107261de838306d60e0c1d783bd05720b241ab911100360d9c7ac411da032307a084c027021204740d881df039109161228cd883bf01240ef8e0f048b07b497e875c83bf03b413083628393047402491af1a7506c6024830318e10476122804919a6381c7d88e09091e367c38a866f1c8e0472084c02704c206c4130810903920bfc06881df193d034610a826d01a209e46dc40d1870240ac00c83e304aa006c17f83af01a20e9c135421585fe077e253850b03da41b2066c73b22de085406641c984c2042460781571865071e30686010a5e3c947c9872c82af099461b82ff075e0f8c8158019070246c408384a70a160d0422a860d0a5e1cb4723848d0391042664d8109059e0e040f683331df219d433787331c8e3ad4101811d1c522d5c715901d2472190c253865103de3dd44d681c703bd0476294848d222604746bf41078bc2097a068c439024a474408390830626055c14680d122da12841b8427188ba4c2411c8f3483633ec413881b1075e0e0c1f1902b05fe009414a42719a9a09b6095899d07c640ac1c082ff004a1cf400c9331253d03360668156836306c4713426b81963ba2070c2c301c109961f08c49091a313a12dc25b18f9098e130818c8293046c0a4409fa07a063a013c177013e009c0fec049174d009e04f81fd004d092e021912a83fb09840c9818d241904fe5d6848f1741047608e833303de0afc0fe82ef0b96) (ReplayFast.packedGroup 6 0x9a4910906f0dfa000402687131db242e43ad84af095244f41e48f80813305a404a808302e502560438169010600e404a81eb0a1644bc33a866f0d621c4c72392810132082c01490450456058c51c409987b22e3a04ac00b02d22eba043c04902d204fc5d340838016030411080b1012a02640438083170a288c1f68b708107020c39d812f0421020e01c8083023e0124005833b17362e4c5158a2f03d6142c8978eeb0cea19bc38990d7044a489c2f984af09522e64213927308c61bcc73d8721040e1332043c00b01820884058809501320cec04f8a25170a289c5118b7516e2021c09480751705021e105808700920cec134922120de0004026842d085e3b6489e84af2455027e222815b0072027c0ae81eb0a1644bc77586750cde1c4c723875b0dae411204fc0390092002c19d8a2d17362e4c5c6850b24d244bc1ba866f23fe06845cc40958016030411080b10132027c04a82431701025604f800b01820884058809900920cec01c80a1041602520aec00b175d02865c99227058a2e5a04fc00b0182088405880990092027c0918beb16fa0a045db409f8182002c11080b10132027c105808506760bdc0508b8517022dd40ae8425090e0dd436292b317050286105833b012b025400592d917fd025689786750cde1ccc35887131c8e02540b88a4b0355027e5b88b9b172e0a045c6409980920df456f809919ae0b7c60b409986fa08842a7922e8017002c0248ba70132027c98f802f003204b431483b907b6260c25384dd1db20dd41b783a308b5027e0058bab013e121c0058bac813f0284110809f0131055602c901281b70dd438c805983f20162050c0c10016051204cc17d001602645bb81810735026604c817d0a52298431480db06ea0284005817b0321028605081548323002c0c7cbc9091a2f3a0c0d019013105fe0fb805882fb0264005852914c204ac0be8a2906a905f604c862901b60dd404c812b027e08842948a6100a607dc02c810706a9036e01c83c512ba3b5a04cc00b16e604fc04c800b25c1026604c83750442014c0fb871900b31474011805903c23fdc8d5400b8016036a033c04900a634f2005c0170016012456f8c968017005c033801703ae129c1be800b03ca088402981690772063c00e81bf033a0e1c28e819903c2152c169899082d3005c56f8169181d036e00b806780a6011c64f400b802e075c1be8035078a1be437e86b10df619ac3508221001602d40fb92b68017056c0054047837e0752005c1bf26ba019c116800b008e0a7406d819f0cbe1a2a0b4c01706fa00d40b441718baa175c2ad413f8182005c0b8813e82f7123c5d6406580ca12540d98bfc80cb01945e3417396ee12545c041718182009c00b801b02e205cc5bb8499171105ce36c837500e505c60608017028b064c5d540c18182005c0fe40c1804e005c00d826101823c240a2801903f6049c84e839902e20dd41b6836f047202ac199871909ae05cc35e824d09ce091a0b9d19101c605f20b8c45324522eba075c48d181903060138017003603040b98b728183009c00b801b04c203041ba80eb069215fc0d78bb281d74b4c1de836b07f203ac94740a1876a470c28c83bd22b61d7c0b885dd05d5017e09883bd07f21c648ae80230086132402f80a082ef010c80941738a262eba094c34906ea068473f40d1a3762e9a060c6d916e5009e5d180178036005c01380c11a4a1f1c1794027804e034400d837d006a42e41eb81d7094e0ba2068c01701a2009c00d83491a4a0a64614837d078a1be433881d7094e00d485c83d7216a3b5c08781e50a6e4b32068c049004e005c00d80d102520e5c68c4129806a0df494490b081a3009c21983b50092005c00d837d2032314c7b190f8804f005c0138d1c8183005c0248d190036034400b8c92804f05dc00bc173004e005c00d81290182123c1a4857f05323552060cfed018104a60b9801b0252123c3e38d528253009c0f8801b002e009c09487c71a2104a61db8129213905ce00b80271ea20e5c0b6c06d0287012408ec4991a7d03ee1cb806c804f006c1be86d9004d02fe247825c804f009c00d80bf069215fc14c8c38817f009c00d87c7190a1234646402780360df436c8026815f40640364027804e005c057811d02e502be01380170036098405f9019150202ba05fc0fb0afe0ed401a816c815f456c39b901307f20e1c18d812f201644642f68334805746ec0364017805602bc00d8261002e081409981430afe125454880bf00d9050e229813386fa48a464e40c1869215fc06040bf877a02fa079d01300d9005e00d80af005603cc3e3837d21d200d41be834f094e0f5424a8afb15f2005a079c0f30f8e114c0de40f38f8e114c02480d11a7500ae07980af003600ac671837d0266123c6564133a452114c672402b803602bc09987c7005503ce00d80af02661f1c0158ce50afe07fc0248cd3006a0df41e281d70df619ac809838700863f2c4d740bf877203cc187828505f500ae0228085006a0df419d90b9078a075c0ea802b0dee129c0e081bb0322391c32a83cb017e0f545ad81d31b6104ce3e384531a9902be00d837d0db2012405792831859030614c8d14815f006c1be86d9186e006c1be80af0db2108a00bc045010a00d41be833b078a3b640ea802b0df21bdc0e081bb0322391c00b8ee90146)) (q (ReplayFast.packedGroup 6 0x23433a87330112002c00b8083075e44cc1f184a7226a474a041c0890002006c00481eb006202343378e470056012429480e9092638547c38cda802f000400d800903d600c404686750e660224005838d264a02240158049002e0c2402cc49524dd005e044800100360884058800903d600c404686730cd619bc72386750d6200ac0248059002e334a02cc0890002006c11080b1001207ac018808d0ce619ac3378e470cea1ac40248493002e336a019c4971a7d00ae00480010036002c11080b1005600cc76686730cd619bc72386750d62016436a80192056020c00b80e0810708148398ce280b30e0c76686730cd619bc72386750d621ccc0f58ad5040601641d782ff07c6129c25d84c3004a14c429a8a8b212d01668b580591dd2005c0b18db900cf121c6d9405999ce121c67640338056002c000801b001207ac3ae84a71d9a19d439990d30d620bfc0df916b0ca209fa015c001003608840588009001600ac1c183bd06d63b34339866b0cde391c33a86b1257644ac8dd83f9003200cc03780591dd204bc0c48f5a80b3339c24a8cb2806706345508017837e45ac18e801680570e0c004800100363b3433a871303d6142c3ae84a7077a44ac1fc915d003213241ac8e850aa9002e000801b00920024110800b18b23b340df86750cde19cc3588e470cd645ac18e802b00da02c400b8cc4805701241918de88017002c000801b001200ac69880331886123c0a940339d9a19bc72391bb05be0dd40198ca9091e332a015c00b0002006c00481e9044202c40154033a3760282015c033037e00ac6318c15077e134c022914d22ca0dd41018e4d0a463bf48dd8f9a805706fc76686750cde19cc3588e470cd645ac18e8017199e46ec013c1611995005e02288991dd1002e004850b0002006c0f48033037e45a460a8ecd1dd619d4358916b0ca23342004c0090016048c0248009001600045ed8017235e2faa00bc00b001203fa005c0090652009c00b8009038a002a013c01700a600040248009004e46bc6f34027802e46bc000801b0092002462c8049037e472466240178002005c004905d05c1005e00480670002006c00480170056029a00bc0490012325a005c00105c1002600b8009001646bc80c800117c200042468be68017002c00492e100a6020c000801b17222dec5f28bdf041645c433784871c8e2f840bb80a2802f2ebc004c009004e01041d9838306ae38fc25d801714c201641df8523020a393416e80df0c1207d40f040598002006c11080591ce2120c09380b480b3079464e889d1aad009e01380178012002e5308001003608840fc805300b20ee428e800b025a45e431483db018a137427684bf09720b041b880df04e1002e000935b001634ac00084871dcd002e000801b0442014c0aa40098002006c00580091a5e30d400b81db0056355a00bc0171a9a0adc107401783ce3be43378e471f0e29840e491bb14c238b424a818d1b79002653080170011020e81e8a64801300240418a6d18be121c62e83c718ca1244621408380a600ac6fb8047891a37f2015c20b15a9002602982210011002e530800b1939009e0008d2e8017002c00bc38314ca13048d68019003a3f9c08380c30201002e0008c94801305fc8094001809200240439213000240e400c808322e6012400480272426002c0138001002e02fc0234027804e00040248009237603ec0154027809200240139213008e009c0058001002e02fe1c380a0802f005c004867b0ce2268404ccb89091a2e0a013c00b0092020c004812b013206a45be4017804e020c0008259002d020e043808281430efc291903909a6393402180a3013f080c8b34099a3760002043c001009200240684001801200045d8408380124b82005c00b00122eba023c0091715005e09f81fd0013005c023800880eb097405f849919dd017e24a848f19c501361db82dc80131f1c0058c9c8003017c043850b00ea0004004804c8003028402f8001010e020c1f680c7146a04f45284075809a3c2402f80a10002021c041833b01322ff403a8bba8133017c05080850002021c0418bbd20b5002604c908a8003017c04f8009000201240438083009a0e5c07b409f809a000400480490106027a004c04d1e120022000c05f010e142c0268001216202661eb858c8003021c02f8083009a030410580490012046c0008375013203da000c00900be0304024820b010e020c83785d70002489c521400980be03040248087010600241ba80e701ef290c1f640e78e32457402184c91cbe40bc1e8400980be082c042808701060cec1e28269244241bc37c86f70012175c3498e470002411412b8a4b146a03dc07340c181060c9204fc3971725017e04f805f010605ea04fc05f0182020c0c7405f809a017c024808301f2027c07dc49917e1027e026805f013e009c0fd910d00322a2207cc0c101f502860418b8a80bf0134784805e8133457438c84c9013240bc51840998042010c8078efa80bf021c026802703f603040418099013e0dd40508bc717760194024805f17d5028604180c10325027e91480868133020c04ac0f9171d021e0058baf0107005c0058adf026501360b4808300160124043809516fa2e145b88b770132013482286810e261d6c247862d22b62e0a026c12f02721cdc5c1400184160214024833b078a) (ReplayFast.packedGroup 6 0x9601280150092009c289811d00d9009e024800502f10096130801500b201b4024849524de0164036802500924dc424c8e1500860002012c049000a051a00ac01500020094025802b004e017c648402b80560094013848f0002012c036874900d2019c002848700ca364a034c0010096121c6c44065810a031c232905a805700540128065000201fc015874900b6009c03484951c5101a6000804b092a01a2013c02700c900ae00a8065000200f40249173005501fe000804b000a365401384951be101a61398b5307d9016e000804b1b162bdc1f68db8804b00540328001015200f42b28069004a00041108261015200f42b281d100922cfc914837500b5009600080a9007a1594012806980b203b2012c001015200f42b2802480cb00540008069009601942008c1080cb0054032806900fe020c24780010096310453183ec80ff01240008a7b18ae31ac3a482f480d301a4247807e810701240008c2d0e9230da03fc015186501be26b8213036901a602c8c2680cb00540028108804b00140a04015804a005403280010096410c1a140658002012c821806d0002410c024926e802b005400080a9007a07441c98005254a0884130805ba6ae395c8e740599eae0002026c5930b3a131c83f4025886600941e0804d004a012400087491859015e0058001208601b2021c3930afa0f042198ef51cd6046426a84cf0c6618d4758901b05b500960138024807f000402490431ba5009e1378000804b00940009043000a06e40248c5318b229bc1f68c16804b000499b80158002410c211400b8002001400f80ad0002001479d801e800b0054002804900160162002c001000a012c00a806c801f410c6a94005800a4aac0c58023001e0004129803f072207442be92bf238d005600087490009003e0f782bd0399002e7638000800b00047638004800f04940524005800e03c424a8001000e01b47ab800480130cbc960400780023ed40058009000e3532005c0011f6a125400480071a21002600080551caa0012003c007001209cc00a8007001638a42478db28017003c000838500aa0744778800b094e4c6a007c0150002003c003825a803712346e04015800e2a32007c385015238fc9b39128801701541c28f9080130884000800901660052004c007044214a400482c3001d00260008385225238fc02a80d909ba3bc420392a0800f410c000c0010012001c5d24009804e00940ed800700ae4b8401280010036002c00481eb000e06348959227145a29342d28a370086028c7248f8480af001c0a2402f840604bc03b40258092001c5d380010036002c00481eb00ae016c012806920560bfc017886a804b0e04003800100360094004405b80ae0e0400580070012000400d805b05fe4aec25388a90135016e000801b0012001c03280e70129015e0038a5700ae2f340c6805a80af001c24a848f00ae3002034c00725c1016e0758c048017002c013c00703f9002e0058027000e0262023ce4705a9009e000801b0442005e22880dc80174aec003800b1702001c0058a250491002e8dd800b0706001c000801b0012005c012c18d01ce28b200bca570319002e1d983bd02be01bc1c18e3f22520dac7ca4007802e00940058027000e076c2114007802e00940248c2d004e009400586d500860e341df836b1c9a134c00380170002006c004852900b601a42438a7910ee14840234069804a002c1c680271c9a0efc1b5805b002e070a02dc027004a002c36a8043077e134c00380170002006c0048a7d183a14840f48047837e027c8b24027804a001c00b81b1004a005c000801b0012009c0f481bf22d2303a013c0250016011c00480010036005c003802718422a0c0ab40478012000400d8017000e0094013852900b6121c023405b8012000400d8017000e009401384871901011e43b889d1835009e60e88a3190d00960038001009200940bc8387004a001c02384d3077e40e47268043004e000400d800903d206fc8b2820324a5009e0008026808f009400380010036002402d806903d206fc8b48001008d01a6003802500b600040b0405b8012000400d8ccb114637da015ce0709263842012d023000e11441674007802e0094003800b25760e0c000801b001200ac07380e48057005c01280072376002c95d8a831902063424a8c4c804b001c000801b001200940158387237645741cb81a109922cbc06b8a928057001c95d8025800e46ec0038001003600240128387005600940008d308057039c664849319a100960038001003608841d98383004a057c1fc818d1fd609f410f8409255d0096020800707060ecc1ac84bb077a0dac1ab806f02be0402003c0170002006c0248009004a001c0058c1718de01147c3850b04d219ec1ba8ed31fa60c346384007804a000400d80490012001c0f48150800f408c0008049000e0aac6f04007804a1144000801b009200241108309016a39c40f2802b0a160e3471f84a70a620d0c24c8b35000e334a015c049061212547054025804a10cc1e0802b00d2002a015c135004b005c2118001009200946f0800100920aaa012c0490082016c9bb8b3b09262d1a00bc0010036002404481eb00620234015800b0cea1ccc00b807f071a00241d7913307c6129c25d84c3004a14d4306899d08aa01bc79a40178002006c00481eb0062))) (q (q (ReplayFast.packedGroup 6 0x3c5a05cc10f022201241d78f04816307b404740a984960092050c16f000d017600380330442098402e80c701134ddc06c405d80ba022403e80070442098401981fb00de0164077802908ce044a046c18522550226019807d000e0ecc1e0810280bb001c110826100660174035c0330782066c003405d815e03849bb404da30a0052019c06d0066013402e80a100b201fc088918480bb021c019804d00ba059403f405d81920202026c06d0076001c7638080807b122c040403380660b3a01dc48b010d00ce003902300f900260198308800f014c04c80b50012001c01d815b00d2025401a91bb00520de401e807d0a26019c89781eb027500f68dd802902ea00f201dc009237600ec03e800700da00241e080350052041c1bc843f0db2019c89790d10cdd00f682a80668077002403681350102008624b80748013021c00480198102004624480748013001c0048089008a017404380190162019c0f58fd9054601b4097813d0022016200cc03b0a263f640364011823e10e490d8e7d01723a6401080bb110240e42014009800e002403e9055005240e400c917280130024014928300cd0026003807d010e019c0048f5100d9002609c84b31d91001e03f8099001200e404480f10052013c00383bb010200f4025806d020e01ac008403d805202d401c8513007601b407e810700230b640434007805202d401c80110096019c03689a1020e19bc7238523000d004606f80b500721b64289837500da15f40e8803b01fa023404380110cdd00ee0f680b4806700cc00f40119c8e412409792bf078210cc240801108fa18cc28f856707ea169c2f585048023013c72386e52092392c097820304650026004807d009a02d402580f100ce00a4040806d096607a4291803b009e037c037803d1e1207d402c811320ee405415a867b0022078479186a10346008c10e81b7134d0136137807c801301f4054803d044209842be81d107262b3c02693570432002412740f18e9201fa050c0f101410146028804a821b012c04f410b857e0432030c1bf00c104260189000820f00a48008058820b197404340278ec2009a078c13101e103360669312820307cc7d580b681ff12cc94d40fb9e120002039c38700e502de99680b681f3062c7f140f7871a0fa2079c0b500ce01a404a827a81974be41d583728143032c05040f182720152000c00123f903b600081e281d7000445340e98002291a073c001149103960008ad881c300045a740df80022aea06ec00116fd03660008c4481a3000463d40c780022bca062c00117ed03060008e02817f00046d540b580023512059c0011ba902be0008c72815b000470c40a780022d2a052c00118e902860008da8813f00045fa409b80022f7204cc0011a5102560008abc810f00046a140838002351a040c0011a8101fe0008ba880fb0004617407580023522037c001157d01b60008d0a80d3000455c40678002346a032c00117f1017e0008d8680b700046b14059800233f202bc0011aed01560008d74809300046b94047800235ea021c001177100fe0008d6e805700046b04029800234d2012c00117d1007e0008dfe80370004702401580022fca007c0011789002e0008bd4800b3264000c001091e002a000c0050002007c0078049092a338c8218cd2801f007c000801500aa003c0258028801f000400a8055003e003c0e881f300360094014c0f3195d009600081d1001e15fc1c58055020e14a453080ad04a20202002c005091e00142308001003e00940258074804b007c000848d1eae32d2002c00f003e00140ad8143203201d2002c01f001e0004002804b015e32ba002c00f000a15fc014901905320092014c13700010096007801f203233ba00fc01f0016003c02983ad003e012400780530002410c69e401f803e002c01291f8804f41140988cfa804b0004821807d003f0094005801f004e0a0a00fc00f00020fac0058049003d009e8b881e70cea19bc3588e47004d0096000800f001601240028025092a49bc821857f053212546a84025a592003a00fc00109320b2c1f0401b831601ba005c0570016089a00ac00b00d9003e00f801b002a003c000401b8002006c110804b002a01b402a80f31b6e12346df401b8036000400f8015001f123c007401f802a0ca200dc0151a2200047ab80150002012c6c64015805200043a4801f0036005424c8cf2802b00549b88024803f0054012801b003e01b4000805520724dc4659401f800a0004289801e804b006c0028c94803700040148749002a006c01289a10cde391c33a86b103d600ac24c848f004e49d2015c00100521d2400a801b004a268433786750e260884025904300b6011c689402980360004110804b02d9009e1058a332089009600d8015000a000401b912f004a009c247874920862cac59380291bed009e00a8005006e009400d912f000208840258aeb15ce00a43a48d98804b006c000822100960124002814e8037009400a80010036009c3a4802b26e200fc2478dde8057000402593711b1d009e000801b009600940028d83091e069200dc001004a0054013874900364dc414b401b8002009400a80270e92144c02a9371003648f2013c02700561264002810a805700ac246800500b2366a015c00500023d5c6ca40278002410c012c0010092009402582831b09) (ReplayFast.packedGroup 6 0x24041801500320884004800b06ea457426480d701b602d2005c0151f0e19f4335867b0dba002c01a804500320d340388062802b088400a40198442012c005800900fe00641bc80288033247c041400b8132002c0088f89003200bc45180668033004482e80b48023000c03e400b813200ac00180dd083e00ac074818d004a0cf400480650006037402083b301ce02147c4800b071a3e5c71f81e9094e414421281490085001e022820b22a9000e0018011000e020403f801b003200a41d291af0131006600380030102004480c80188037001c03f8019000602040088433005e019c7c3867b00364064014401b876a46bc04c83791ec5000e008802f0a9e000c02c8079000e00640018059087e01fc008801b0cf619c4843823700d9006e003807f01be01bc00880191d6a080c0f98fc50046404c01483a50035000e003807f0062037c0378069012a00440178019022a41c48c2866f0ce204c472380331f0e3ad41ba8067040607cc7e280230e3200a4001801b9f460262008c0b500360044003801900ce01fc00f80990a260e940398028803f001c03f80310032037c037843308c20ebc1f18f5d23a6043c045866f1c8e007c10181ac803700bc003820b003607ac1e7807e8037001c5d7822100350046008800700fd0046008801b805e00c407940118102001c03f80b5005a00c400380190036022c94880108037001c00c802d044209842898099031a00a401780850cde391c9b08eb51dd21094101812f00360162016c02f0a1601b407590871ee246143378059025e391c01e8eb4800f0024041802d000e020401b803901d601b4245808b010e19bc8218e470052041c8248e4b025e00f610180ca80733d5c003402d805a410c0438ec70132001c7ab806d222e033402c402d9d8e0264003806f005a04049b880b4805b001c0048ec7013200e47ab806d020e01bc1108261094e4c6c05a857f076a02dc07a83c30c3a00b475d4007809600f41a48007010601b403381e722e20acc33780291c8e410c082403d813200f40438ec7009600bc821806d00ce00a43b0867b0ce2020401b9084807b012c03680991d8e00f2019c031008a19a433d9338803301fc0438019222619ec338803322e2019a019c08700fe0064889867b0dba19c409e80330e2a088413091851df2043c08881e5007e0f8c1d780b50c5205ac22e80c7097900fe38a80b5013218a42bf82408033006402c403380fe0064043803100b20c9c0404019810e0064019807f006200bc19b80cd01e500ce21c807f006200bc56591b1023e026401983b5019e116c1f283dd0c3a03b4037802f0a9e0aec7e08fe7078500ce05a851301e5000e01890710ce619ac3378e470632000c96d8f36805f0024041402d87ba4c1200fceb50146392c054809e80370afc92e80768023045402c400980a602d400d81ed001200448dd801b000e00ac00f866f1c8e01fc01680291c96169400385250a46006c0228009002200ac00f86730cd619bc13385dd0c6603dc03380d500c100b60038009002208840a5402b8096094c0694011803607b4003801b0012014400f866f1c8e0044043911300fd00460088058803f3be403f401b80fa001c2288008802b012c03f401180a602d4004801123ba012c03f80150cde391c2918eb5005e3ba200acecd00cd0046004929100220054003801b070200a200dc007076644a471f83df07ce00a41df836b1e3200b405e40158012001c8d880af014a12240684011802a00440434015800e00248d880af000e00248d8887b0526046c1c6812103ca02cc00a912907be38fc05380e1009e06fc148822e801301b4015801b00d600ac00f80090066001c01f80b9011900ae00f800900d6014c01983c1000e00ac02b81310222000c0cd804c8057007c004805d00d6014c0198007005607ac04985232186011c024402b80560424005401f8066007c02f91bb0611017e00f805f0037125c01991bb0035017e00f8033000e46ec058401f806610fc004806b00ba014c00f80bf00be003c0f38088803f00cc21f800900d6014c00f8117011e01ec062408f80d6007c08b8033087e023c035801f022e00cc21f800900ba002c03dd08701b2461200fc053003e01ec056401f803e00cc21f800900d6001c0f5852321860054044cecd079e19bc1018e470112412203dc0a10065007e02e8033014202ca004c033000e410c763800900da007c0038ec700ba01ac02980330176012605680b3009202e40f5807a803f001c763803320860024019843f00d6014c00f80c1017d007e027806b003e00cc21f8117019200dc04880d91ffd023e0f59175011e0366337812f1c8e392c101810a8193007c02e84971a49007e019843f000e3b1c821806b00a602b400f80c1a1320e543374089825e042a035c033000e0224003806b00820302035c06b092e0342060c06f01be001c9ba80328113031c578808880d700cc003806b015e0384053937680bb0174036408d8262461404640b18782066c00f408d802a4aec012405d806601748ee80b1017602c424b8007011a006a05dc003008f125c02340b1800e014c0588057015a3b1c95d80c502120302058c0bb000e02e405880c9011a007a064d2bb005100fe02492bb007d02ee003822104c20f04097813101ca01241d7843307c6474c23e862707ea)) (q (ReplayFast.packedGroup 4 0x14ba003c011001a0002001c00300fa001c00080672046003c04c40078016002400980830a16001c31780748027088403f804b00da124403a400fa66e002c19d80090106142c03f80451ee60062006d0230131002e008800b01690006000808080170004040800907a604b40fc851d1fe200740ee933d043e0a2c3a083b913150006008800b0002114c006400b816a002c07d8013001e00bc28580850d861cb407f80748017002c0064013801a00047c48098801f00040068f8906760262006c015007601b2000c00f00da003405a81271e12019c0048201089e120c00e80c310e2066435e9177043e0a24005804b005e082c0048085000218fc0ac8059010e01fc04c8fe1027a06fc19d867b12c609dc4b2400f802a00ea006c00f00ce005c0178013208600341848f0902ce025a006c0670026006c0079043005e07a4285820b001a3c24013870900b5006e017808520b6109400d80588027019c00b80131e1233d42458054801f019c00b802f1146142c105800f001a465200bc02f11460214025800b021a108482d8017013500667848058802700bc285820b00da003600c800d0026405200dcf090021005600a802100d90066098823505cd0056008800b8016019c055800b04c2049c19981fb013a060c0c3806f073e053407c80e28017) (ReplayFast.packedGroup 1 0xa000400180868003002c00084b3000d00060008011076e00bc096921f1e360f5c30680070016142c82586e10e66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27228 : (runProg 6 (evenMask 217) (s27228,get4 s27228 0) p27228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h48 h56 h71 h74 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4356 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1141 94),Z5705,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2209,Z6872,Z2209,Z2209⟩,⟨(R u121 Z3138 121),(R Z7771 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z193,(R Z4776 u8 8),Z193,Z193⟩,⟨(R u91 Z1385 91),Z6092,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u112 112),Z7025,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3388⟩,⟨⟨Z643,(R Z5008 u56 56),Z643,Z643⟩,⟨(R u27 Z1565 27),Z6342,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2696 116),(R (R Z7185 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3708⟩,⟨⟨(R Z826 u112 112),Z5256,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u108 Z1846 108),Z6725,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7396 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5879,Z1201,Z1201⟩,⟨(R u37 Z2278 37),(R Z6899 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u94 Z3194 94),(R (R Z7811 u104 104) u128 128),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4834 u8 8) u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u27 Z1402 27),(R Z6162 u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7052 u10 10) u71 71) u74 74) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3489⟩,⟨⟨(R u94 Z705 94),Z5082,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1624,(R Z6540 u104 104),Z1624,Z1624⟩,⟨(R u101 Z2740 101),(R (R Z7235 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3786⟩,⟨⟨(R u18 Z905 18),Z5415,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u101 Z1894 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2940 121),Z7458,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4612,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1245,Z5992,Z1245,Z1245⟩,⟨(R u101 Z2320 101),Z6934,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3265⟩,⟨⟨(R u27 Z518 27),Z4904,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6209 u10 10) u74 74),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2579 116),(R Z7115 u71 71),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3574⟩,⟨⟨Z744,Z5122,Z744,Z744⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6594,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2797,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R u18 Z1003 18),Z5497,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1998 101),Z6781,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2974 121),(R Z7488 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4184⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4720 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6034 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z6998,Z2382,Z2382⟩,Z3337⟩,⟨⟨Z596,(R Z4933 u56 56),Z596,Z596⟩,⟨(R u94 Z1540 94),Z6276,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2677 116),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3639⟩,⟨⟨(R u48 Z784 48),Z5196,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1773,(R Z6670 u128 128),Z1773,Z1773⟩,⟨Z2840,(R Z7335 u104 104),Z2840,Z2840⟩,Z3875⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5595,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2148,Z6843,Z2148,Z2148⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7735,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,Z5778,Z1156,Z1156⟩,⟨(R u108 Z2257 108),Z6881,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3150 121),Z7784,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z247,(R Z4782 u8 8),Z247,Z247⟩,⟨(R u91 Z1390 91),(R (R (R Z6101 u10 10) u71 71) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u48 Z2438 48),(R Z7030 u128 128),(R u48 Z2438 48),(R u48 Z2438 48)⟩,Z3432⟩,⟨⟨(R Z668 u69 69),(R Z5052 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1580 91),(R Z6348 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,(R (R Z7193 u10 10) u74 74),Z2700,Z2700⟩,Z3719⟩,⟨⟨Z830,Z5310,Z830,Z830⟩,⟨(R u108 Z1853 108),(R Z6730 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2923 57),Z7428,(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5956,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2290 37),(R (R Z6905 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u94 Z3204 94),Z7835,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z391,(R Z4847 u8 8),Z391,Z391⟩,⟨(R u91 Z1423 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2547,(R Z7072 u71 71),Z2547,Z2547⟩,Z3512⟩,⟨⟨Z712,Z5093,Z712,Z712⟩,⟨(R u94 Z1634 94),Z6550,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2753,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2753,Z2753⟩,Z3792⟩,⟨⟨(R u27 Z941 27),Z5448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,(R Z7463 u104 104),Z2946,Z2946⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4640,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1249,(R Z6000 u104 104),Z1249,Z1249⟩,⟨(R u48 Z2341 48),Z6941,(R u48 Z2341 48),(R u48 Z2341 48)⟩,Z3271⟩,⟨⟨(R u91 Z544 91),Z4909,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1527 94),(R (R Z6221 u10 10) u74 74),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2594,(R Z7131 u71 71),Z2594,Z2594⟩,Z3579⟩,⟨⟨Z754,Z5136,Z754,Z754⟩,⟨Z1712,(R Z6605 u104 104),Z1712,Z1712⟩,⟨Z2803,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z2803,Z2803⟩,Z3854⟩,⟨⟨(R u116 Z1022 116),Z5509,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u57 Z2070 57),Z6788,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2978 121),Z7649,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4204⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4747 u8 8) u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6055,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u48 Z2389 48),Z7003,(R u48 Z2389 48),(R u48 Z2389 48)⟩,Z3352⟩,⟨⟨(R u108 Z609 108),(R Z4962 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1544 94),Z6310,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2682 116),(R (R Z7162 u71 71) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3652⟩,⟨⟨(R u48 Z793 48),Z5216,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R Z1791 u39 39),(R Z6685 u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2850,Z7359,Z2850,Z2850⟩,Z3880⟩,⟨⟨(R u18 Z1108 18),Z5640,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2160,(R Z6848 u104 104),Z2160,Z2160⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7740 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4448,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1170 u21 21),Z5786,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2265 108),(R Z6886 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3166,(R Z7790 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R Z272 u38 38),(R Z4803 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1394,(R Z6112 u71 71),Z1394,Z1394⟩,⟨(R u48 Z2445 48),(R (R (R Z7038 u10 10) u71 71) u74 74),(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3441⟩,⟨⟨Z673,Z5065,Z673,Z673⟩,⟨(R u91 Z1590 91),Z6456,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2712 37),(R (R Z7199 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3741⟩,⟨⟨(R u18 Z887 18),Z5342,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u116 Z1860 116),(R Z6738 u71 71),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2929 57),(R Z7445 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4552,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R (R Z5961 u10 10) u74 74),Z1235,Z1235⟩,⟨Z2299,(R (R Z6911 u10 10) u74 74),Z2299,Z2299⟩,⟨Z3234,Z7846,Z3234,Z3234⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4867 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1427 91),(R (R Z6194 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u18 Z2559 18),(R Z7079 u71 71),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3550⟩,⟨⟨Z726,Z5102,Z726,Z726⟩,⟨(R u94 Z1644 94),(R Z6568 u128 128),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7255 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3813⟩,⟨⟨(R u91 Z973 91),Z5470,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),(R (R Z6762 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2950 57),Z7476,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1253,Z6009,Z1253,Z1253⟩,⟨Z2365,Z6972,Z2365,Z2365⟩,(R u48 Z3280 48)⟩,⟨⟨(R u91 Z557 91),(R Z4917 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1532 94),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2623 116),(R (R Z7136 u71 71) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3595⟩,⟨⟨(R Z772 u71 71),Z5178,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1737 u38 38),(R Z6622 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2817,(R (R (R Z7282 u10 10) u74 74) u128 128),Z2817,Z2817⟩,Z3861⟩,⟨⟨(R u116 Z1034 116),Z5550,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u121 Z2093 121),Z6819,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7657,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z184,(R Z4759 u8 8),Z184,Z184⟩,⟨(R u27 Z1377 27),Z6066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2420,(R Z7008 u128 128),Z2420,Z2420⟩,Z3373⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨(R u94 Z1548 94),(R Z6318 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2687 116),(R (R Z7171 u71 71) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3663⟩,⟨⟨Z809,Z5221,Z809,Z809⟩,⟨Z1815,(R Z6713 u71 71),Z1815,Z1815⟩,⟨Z2855,(R Z7369 u128 128),Z2855,Z2855⟩,(R Z3894 u8 8)⟩,⟨⟨(R u85 Z1124 85),Z5666,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2193 u44 44),(R Z6855 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3106 57),Z7754,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1183,Z5814,Z1183,Z1183⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6893 u71 71) u104 104),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R Z3181 u30 30),(R Z7805 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4810 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1398 27),(R Z6146 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2455 48),(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3460⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5074,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1597 91),(R Z6462 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2732 101),(R (R Z7229 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3763⟩,⟨⟨(R u18 Z898 18),Z5381,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1889 101),(R Z6743 u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4588,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,Z5969,Z1241,Z1241⟩,⟨(R u101 Z2311 101),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z443 65),(R (R Z4890 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u116 Z2568 116),(R Z7109 u71 71),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3566⟩,⟨⟨Z733,Z5115,Z733,Z733⟩,⟨Z1659,Z6579,Z1659,Z1659⟩,⟨Z2790,(R (R Z7260 u10 10) u74 74),Z2790,Z2790⟩,Z3820⟩,⟨⟨(R u18 Z990 18),Z5478,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1941 101),(R Z6771 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2954 57),Z7481,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6024,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2378 u112 112),Z6992,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3321⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4925,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u94 Z1536 94),(R Z6264 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2639,(R Z7143 u71 71),Z2639,Z2639⟩,Z3620⟩,⟨⟨(R Z776 u71 71),Z5185,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1761,Z6661,Z1761,Z1761⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R (R Z7291 u10 10) u74 74) u128 128),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3866⟩,⟨⟨(R u85 Z1077 85),Z5588,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6824,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7673,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4255⟩⟩,⟨⟨⟨Z189,(R Z4767 u8 8),Z189,Z189⟩,⟨(R u91 Z1381 91),Z6078,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2428,(R Z7014 u104 104),Z2428,Z2428⟩,Z3382⟩,⟨⟨Z628,Z4997,Z628,Z628⟩,⟨(R u94 Z1552 94),Z6337,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2692 116),(R (R Z7178 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3690⟩,⟨⟨Z817,Z5244,Z817,Z817⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R u116 Z2886 116),(R Z7375 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z3988 u8 8)⟩,⟨⟨(R u85 Z1131 85),Z5693,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2201 108),(R Z6861 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),(R Z7762 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R Z5713 u56 56),Z1148,Z1148⟩,⟨Z2222,(R Z6873 u128 128),Z2222,Z2222⟩,⟨(R u121 Z3142 121),(R Z7773 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4778 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1387 91),Z6094,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2433 u112 112),(R Z7026 u128 128),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3390⟩,⟨⟨Z654,(R Z5017 u56 56),Z654,Z654⟩,⟨(R u27 Z1566 27),Z6343,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2697 116),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3713⟩,⟨⟨(R Z827 u112 112),(R Z5264 u56 56),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u116 Z1847 116),Z6726,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2915 57),Z7424,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4520,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,Z5953,Z1202,Z1202⟩,⟨(R u37 Z2281 37),(R (R Z6900 u71 71) u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3201,(R (R Z7816 u104 104) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4843 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u27 Z1403 27),(R (R Z6166 u71 71) u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2525 121),(R Z7058 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3491⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨Z1626,Z6546,Z1626,Z1626⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7236 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3787⟩,⟨⟨(R u18 Z906 18),Z5417,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u101 Z1895 101),(R (R Z6752 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2941 121),Z7459,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4112⟩⟩,⟨⟨⟨Z88,Z4616,Z88,Z88⟩,⟨Z1246,Z5993,Z1246,Z1246⟩,⟨(R u101 Z2322 101),Z6936,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u48 Z3267 48)⟩,⟨⟨(R u27 Z522 27),Z4905,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1483 94),(R (R Z6210 u10 10) u74 74),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u116 Z2581 116),(R Z7116 u71 71),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3575⟩,⟨⟨Z747,Z5124,Z747,Z747⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2800,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2800,Z2800⟩,Z3833⟩,⟨⟨Z1006,Z5498,Z1006,Z1006⟩,⟨(R (R Z2009 u71 71) u104 104),Z6784,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2975 121),Z7643,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4188⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4724,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6041,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u48 Z2385 48),Z6999,(R u48 Z2385 48),(R u48 Z2385 48)⟩,Z3339⟩,⟨⟨(R u108 Z598 108),Z4934,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1541 94),Z6282,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2678 116),(R Z7158 u71 71),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3641⟩,⟨⟨(R u48 Z787 48),Z5203,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R Z1786 u39 39),(R Z6671 u128 128),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2841,(R Z7354 u104 104),Z2841,Z2841⟩,Z3876⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5596,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2154 108),Z6845,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3052,Z7736,Z3052,Z3052⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1158,Z5782,Z1158,Z1158⟩,⟨(R u108 Z2258 108),(R Z6882 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,Z7785,Z3155,Z3155⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4783 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R (R (R Z6102 u10 10) u71 71) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2439 48),Z7034,(R u48 Z2439 48),(R u48 Z2439 48)⟩,Z3433⟩,⟨⟨(R Z669 u69 69),Z5054,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1584 91),Z6453,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3721⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5321,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u116 Z1854 116),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2924 57),Z7429,(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4540 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5957 u71 71),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),(R (R Z6907 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3205 u128 128),(R Z7836 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z393,(R (R Z4855 u8 8) u56 56),Z393,Z393⟩,⟨(R u91 Z1424 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u18 Z2548 18),(R Z7073 u71 71),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3539⟩,⟨⟨(R u94 Z713 94),Z5099,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1635 94),Z6551,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2758,(R (R Z7251 u10 10) u74 74),Z2758,Z2758⟩,Z3805⟩,⟨⟨(R u27 Z945 27),Z5453,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2947 57),(R Z7465 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1250,Z6005,Z1250,Z1250⟩,⟨(R u48 Z2342 48),Z6943,(R u48 Z2342 48),(R u48 Z2342 48)⟩,(R u48 Z3274 48)⟩,⟨⟨(R u91 Z548 91),Z4912,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1528 94),(R (R Z6222 u10 10) u74 74),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2616 u52 52),(R Z7132 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3589⟩,⟨⟨Z757,(R Z5153 u56 56),Z757,Z757⟩,⟨Z1726,(R Z6606 u104 104),Z1726,Z1726⟩,⟨Z2804,(R (R Z7278 u10 10) u74 74),Z2804,Z2804⟩,Z3858⟩,⟨⟨(R u116 Z1025 116),Z5518,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u57 Z2074 57),Z6790,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2979 121),Z7650,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4220⟩⟩,⟨⟨⟨Z172,(R Z4751 u8 8),Z172,Z172⟩,⟨(R (R Z1357 u74 74) u82 82),Z6062,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u48 Z2392 48),Z7004,(R u48 Z2392 48),(R u48 Z2392 48)⟩,Z3353⟩,⟨⟨(R u108 Z610 108),Z4967,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1545 94),Z6311,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2684 116),(R Z7164 u71 71),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3653⟩,⟨⟨(R u48 Z796 48),(R Z5218 u56 56),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1812,(R Z6688 u128 128),Z1812,Z1812⟩,⟨Z2852,Z7360,Z2852,Z2852⟩,Z3881⟩,⟨⟨Z1111,Z5641,Z1111,Z1111⟩,⟨(R Z2168 u74 74),Z6850,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7742 u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩,(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4456 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1175 85),Z5788,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2269 108),(R Z6889 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3172,(R Z7795 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z287,(R Z4804 u8 8),Z287,Z287⟩,⟨(R u27 Z1395 27),(R Z6130 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u48 Z2449 48),(R (R (R Z7041 u10 10) u71 71) u74 74),(R u48 Z2449 48),(R u48 Z2449 48)⟩,Z3443⟩,⟨⟨Z675,Z5068,Z675,Z675⟩,⟨(R u91 Z1591 91),Z6458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2714 37),(R (R Z7200 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3756⟩,⟨⟨(R u18 Z890 18),Z5357,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6739 u71 71),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2930 121),Z7447,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4056⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4576 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1236,(R (R Z5962 u10 10) u74 74),Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3251,(R Z7847 u128 128),Z3251,Z3251⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4870 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1428 91),(R (R Z6196 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u18 Z2560 18),(R Z7080 u71 71),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3551⟩,⟨⟨Z728,Z5107,Z728,Z728⟩,⟨(R u94 Z1646 94),(R Z6570 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7256 u10 10) u74 74) u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3816⟩,⟨⟨(R u91 Z980 91),Z5471,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1938 101),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2951 57),Z7477,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z6010,Z1254,Z1254⟩,⟨Z2374,Z6973,Z2374,Z2374⟩,(R u48 Z3283 48)⟩,⟨⟨Z560,Z4918,Z560,Z560⟩,⟨(R u94 Z1533 94),(R (R (R Z6232 u10 10) u74 74) u128 128),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2626 116),(R Z7139 u71 71),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3596⟩,⟨⟨Z773,Z5180,Z773,Z773⟩,⟨Z1755,Z6653,Z1755,Z1755⟩,⟨Z2819,(R (R Z7284 u10 10) u74 74),Z2819,Z2819⟩,Z3862⟩,⟨⟨(R u116 Z1035 116),Z5575,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u121 Z2096 121),Z6820,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7658,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4244⟩⟩,⟨⟨⟨Z185,(R Z4762 u8 8),Z185,Z185⟩,⟨(R u91 Z1378 91),Z6068,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,(R Z7010 u104 104),Z2424,Z2424⟩,Z3375⟩,⟨⟨Z619,Z4993,Z619,Z619⟩,⟨(R u94 Z1549 94),(R Z6320 u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2688 116),(R (R Z7172 u71 71) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3668⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨Z1817,(R (R Z6714 u10 10) u74 74),Z1817,Z1817⟩,⟨Z2856,(R Z7371 u104 104),Z2856,Z2856⟩,Z3906⟩,⟨⟨(R u85 Z1125 85),(R Z5668 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2195 u44 44),(R Z6857 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3111 57),Z7756,(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4500 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1187 85),Z5860,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6895 u71 71),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R Z3183 u30 30),(R Z7806 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4811 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1399 27),(R Z6148 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u48 (R Z2458 u44 44) 48),(R (R (R Z7047 u10 10) u71 71) u74 74),(R u48 (R Z2458 u44 44) 48),(R u48 (R Z2458 u44 44) 48)⟩,Z3462⟩,⟨⟨Z699,Z5075,Z699,Z699⟩,⟨(R u91 Z1598 91),Z6534,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2734 101),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3776⟩,⟨⟨(R u18 Z899 18),Z5388,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u101 Z1890 101),(R Z6745 u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2934 121),(R Z7452 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4080⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4600,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1242,Z5972,Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6923,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4891 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2570 116),(R (R Z7110 u71 71) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3569⟩,⟨⟨Z735,Z5118,Z735,Z735⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6580,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2792,(R (R Z7262 u10 10) u74 74),Z2792,Z2792⟩,Z3823⟩,⟨⟨(R u18 Z992 18),Z5479,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1957 u104 104),Z6773,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2955 57),(R Z7482 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4168⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4708,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6025 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u112 112),(R Z6993 u104 104),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3322⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4927,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u94 Z1537 94),Z6270,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2646,(R (R Z7144 u71 71) u128 128),Z2646,Z2646⟩,Z3632⟩,⟨⟨Z777,Z5190,Z777,Z777⟩,⟨Z1762,Z6663,Z1762,Z1762⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R (R Z7292 u10 10) u74 74) u128 128),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3868⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5590,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6839,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7675,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4256⟩⟩,⟨⟨⟨Z190,(R Z4768 u8 8),Z190,Z190⟩,⟨(R u91 Z1382 91),Z6081,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u112 112),(R (R Z7015 u104 104) u128 128),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3384⟩,⟨⟨Z631,(R Z4998 u56 56),Z631,Z631⟩,⟨(R u27 Z1554 27),Z6339,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2693 116),(R (R Z7179 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3691⟩,⟨⟨Z820,Z5245,Z820,Z820⟩,⟨Z1825,Z6721,Z1825,Z1825⟩,⟨Z2889,(R (R Z7376 u104 104) u128 128),Z2889,Z2889⟩,(R Z3991 u8 8)⟩,⟨⟨(R u94 Z1135 94),Z5695,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2203 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R Z7767 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,Z5760,Z1154,Z1154⟩,⟨(R u108 Z2252 108),Z6876,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),(R (R Z7775 u104 104) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4780 u8 8) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1388 91),(R Z6098 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,Z7028,Z2434,Z2434⟩,Z3403⟩,⟨⟨(R Z665 u69 69),Z5020,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),(R Z6345 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2698 116),(R (R Z7190 u10 10) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3716⟩,⟨⟨(R Z828 u112 112),Z5276,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1848,Z6728,Z1848,Z1848⟩,⟨(R u57 Z2916 57),Z7425,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,Z5954,Z1206,Z1206⟩,⟨(R u37 Z2285 37),(R (R Z6901 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u94 Z3202 94),(R (R Z7817 u104 104) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4845 u8 8) u56 56),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u27 Z1404 27),(R (R Z6170 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2537,(R Z7065 u71 71),Z2537,Z2537⟩,Z3495⟩,⟨⟨(R u94 Z707 94),Z5086,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1630 u30 30),Z6548,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3789⟩,⟨⟨(R u18 Z908 18),(R Z5439 u56 56),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 Z1896 101),(R (R Z6754 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),(R Z7460 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1247,Z5994,Z1247,Z1247⟩,⟨Z2329,(R Z6938 u104 104),Z2329,Z2329⟩,Z3268⟩,⟨⟨(R u27 Z524 27),Z4907,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1487 85),(R (R Z6212 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2584,(R Z7128 u71 71),Z2584,Z2584⟩,Z3577⟩,⟨⟨Z751,Z5125,Z751,Z751⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6598 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2801,Z2801⟩,Z3835⟩,⟨⟨(R Z1014 u52 52),(R Z5505 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z6785 u104 104),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2976 121),Z7646,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4192⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4728,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1307,Z6042,Z1307,Z1307⟩,⟨(R u48 Z2386 48),(R Z7000 u128 128),(R u48 Z2386 48),(R u48 Z2386 48)⟩,Z3341⟩,⟨⟨(R u108 Z600 108),Z4935,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1542 94),Z6286,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2679 116),(R Z7160 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3642⟩,⟨⟨Z789,Z5207,Z789,Z789⟩,⟨(R Z1787 u39 39),(R Z6672 u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2842,Z7356,Z2842,Z2842⟩,Z3877⟩,⟨⟨Z1095,(R Z5613 u56 56),Z1095,Z1095⟩,⟨(R u108 Z2155 108),Z6846,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7738,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4428,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1167,(R Z5784 u56 56),Z1167,Z1167⟩,⟨(R u108 Z2259 108),(R Z6883 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R Z7786 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4795 u8 8) u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),(R Z6106 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u48 Z2443 48),(R Z7035 u128 128),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3437⟩,⟨⟨(R Z670 u69 69),Z5060,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1585 91),Z6454,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2706 37),(R (R Z7196 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3722⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5326,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6732 u71 71),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2925 57),Z7431,(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4544,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5958 u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2294 37),(R (R Z6908 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3211,Z7840,Z3211,Z3211⟩⟩,⟨⟨Z396,(R (R Z4864 u8 8) u56 56),Z396,Z396⟩,⟨(R u91 Z1425 91),(R (R Z6187 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u18 Z2551 18),(R Z7076 u71 71),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3545⟩,⟨⟨(R u94 Z717 94),Z5100,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1640,Z6560,Z1640,Z1640⟩,⟨Z2771,(R (R Z7252 u10 10) u74 74),Z2771,Z2771⟩,Z3810⟩,⟨⟨(R u27 Z954 27),Z5463,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6759 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2948 57),(R (R Z7467 u104 104) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4648,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1251,Z6006,Z1251,Z1251⟩,⟨(R u48 Z2345 48),Z6944,(R u48 Z2345 48),(R u48 Z2345 48)⟩,(R u48 Z3276 48)⟩,⟨⟨(R u91 Z550 91),Z4913,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1529 94),(R (R Z6223 u10 10) u74 74),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2618 u52 52),(R Z7134 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3591⟩,⟨⟨Z760,Z5156,Z760,Z760⟩,⟨(R Z1734 u38 38),(R Z6607 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2805,(R (R Z7280 u10 10) u74 74),Z2805,Z2805⟩,Z3859⟩,⟨⟨Z1032,Z5526,Z1032,Z1032⟩,⟨(R u57 Z2076 57),Z6791,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2980 121),Z7654,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4224⟩⟩,⟨⟨⟨Z178,(R Z4753 u8 8),Z178,Z178⟩,⟨(R u27 Z1363 27),Z6064,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2395,Z7006,Z2395,Z2395⟩,Z3359⟩,⟨⟨(R u108 Z611 108),Z4979,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1546 94),Z6312,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2685 116),(R Z7165 u71 71),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3660⟩,⟨⟨Z805,Z5219,Z805,Z805⟩,⟨Z1813,Z6702,Z1813,Z1813⟩,⟨Z2853,(R Z7361 u128 128),Z2853,Z2853⟩,Z3882⟩,⟨⟨(R u18 Z1114 18),Z5644,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2170,Z6851,Z2170,Z2170⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7746 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4460,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1176 85),Z5804,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6891 u71 71),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3175,(R Z7796 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z289,(R Z4807 u8 8),Z289,Z289⟩,⟨(R u27 Z1396 27),(R Z6134 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u48 Z2450 48),(R (R (R Z7043 u10 10) u71 71) u74 74),(R u48 Z2450 48),(R u48 Z2450 48)⟩,Z3446⟩,⟨⟨Z680,Z5070,Z680,Z680⟩,⟨(R u91 Z1592 91),Z6459,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2722 u21 21),(R (R (R Z7201 u10 10) u74 74) u128 128),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3758⟩,⟨⟨(R u18 Z894 18),Z5358,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u37 Z1883 37),(R (R Z6740 u71 71) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2931 121),Z7448,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4580,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1237,Z5965,Z1237,Z1237⟩,⟨(R u101 Z2307 101),(R (R Z6914 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3257,(R Z7848 u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4874 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1447,(R (R Z6197 u10 10) u74 74),Z1447,Z1447⟩,⟨(R u18 Z2561 18),(R (R Z7081 u71 71) u128 128),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3563⟩,⟨⟨Z729,Z5109,Z729,Z729⟩,⟨Z1649,Z6577,Z1649,Z1649⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7257 u10 10) u74 74) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3817⟩,⟨⟨Z985,Z5472,Z985,Z985⟩,⟨(R u101 Z1939 101),Z6769,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2952 57),(R Z7478 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6012,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2376 u112 112),Z6976,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3317⟩,⟨⟨Z565,Z4919,Z565,Z565⟩,⟨(R u94 Z1534 94),Z6254,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2627 116),(R Z7140 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3613⟩,⟨⟨(R Z774 u71 71),Z5181,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1759,Z6654,Z1759,Z1759⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R (R Z7286 u10 10) u74 74) u128 128),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3863⟩,⟨⟨(R Z1036 u82 82),(R Z5583 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2112,(R Z6821 u104 104),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4248⟩⟩,⟨⟨⟨Z186,(R Z4765 u8 8),Z186,Z186⟩,⟨(R u91 Z1379 91),(R Z6070 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2425,(R Z7011 u104 104),Z2425,Z2425⟩,Z3378⟩,⟨⟨Z621,Z4994,Z621,Z621⟩,⟨(R u94 Z1550 94),Z6325,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2690 116),(R (R Z7173 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3670⟩,⟨⟨Z814,Z5227,Z814,Z814⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨Z2857,(R Z7372 u104 104),Z2857,Z2857⟩,(R Z3980 u8 8)⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),Z5671,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u108 Z2197 108),(R Z6858 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),(R Z7758 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4504,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1189 85),Z5861,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6896 u71 71),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3192,(R (R Z7807 u104 104) u128 128),Z3192,Z3192⟩⟩,⟨⟨(R Z297 u69 69),(R Z4812 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1400 27),(R Z6150 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3463⟩,⟨⟨(R u94 Z700 94),Z5076,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1606,Z6536,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7232 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3780⟩,⟨⟨(R u18 Z901 18),Z5406,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 Z1891 101),(R (R Z6747 u71 71) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2936 121),(R Z7453 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4604,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1243,Z5982,Z1243,Z1243⟩,⟨(R u101 Z2316 101),Z6926,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3262 u128 128)⟩,⟨⟨Z512,(R Z4892 u8 8),Z512,Z512⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2573,(R Z7112 u71 71),Z2573,Z2573⟩,Z3570⟩,⟨⟨Z739,Z5119,Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6582,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2794,(R (R Z7263 u10 10) u74 74),Z2794,Z2794⟩,Z3824⟩,⟨⟨(R u18 Z1000 18),Z5480,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1995 101),Z6774,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2956 57),Z7486,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4176 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z4712 u56 56),Z141,Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6026 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2380,Z6995,Z2380,Z2380⟩,Z3327⟩,⟨⟨(R Z590 u44 44),Z4929,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1538 94),Z6272,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2674 116),(R (R Z7146 u71 71) u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3633⟩,⟨⟨Z778,Z5191,Z778,Z778⟩,⟨Z1763,Z6664,Z1763,Z1763⟩,⟨Z2834,Z7333,Z2834,Z2834⟩,Z3873⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5592,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2144 108),(R Z6840 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7679,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4264⟩⟩,⟨⟨⟨Z191,(R Z4769 u8 8),Z191,Z191⟩,⟨(R u91 Z1383 91),Z6082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u112 112),Z7022,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3385⟩,⟨⟨Z640,Z4999,Z640,Z640⟩,⟨(R u27 Z1560 27),Z6340,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2694 116),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3694⟩,⟨⟨Z824,Z5252,Z824,Z824⟩,⟨Z1831,Z6722,Z1831,Z1831⟩,⟨(R u116 Z2892 116),Z7385,(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u94 Z1136 94),Z5696,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2205 108),Z6869,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),(R Z7768 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4368,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,Z5767,Z1155,Z1155⟩,⟨(R u108 Z2253 108),(R Z6877 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),Z7782,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4781 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1389 91),(R Z6100 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 Z2437 48),Z7029,(R u48 Z2437 48),(R u48 Z2437 48)⟩,Z3410⟩,⟨⟨(R Z666 u69 69),Z5034,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1572 27),(R Z6347 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2699 116),(R (R Z7192 u10 10) u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3718⟩,⟨⟨(R Z829 u112 112),Z5290,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6729,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2917 57),(R Z7426 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1212,Z5955,Z1212,Z1212⟩,⟨(R u37 Z2287 37),(R (R Z6902 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u94 Z3203 94),Z7834,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z390,(R Z4846 u8 8),Z390,Z390⟩,⟨(R u91 Z1421 91),(R (R Z6174 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,(R (R Z7067 u71 71) u128 128),Z2541,Z2541⟩,Z3496⟩,⟨⟨(R u94 Z711 94),Z5090,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1632 u30 30),Z6549,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7248 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3791⟩,⟨⟨(R u18 Z909 18),Z5445,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 Z1898 101),(R (R Z6755 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),(R Z7462 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4636 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1248,(R Z5998 u104 104),Z1248,Z1248⟩,⟨(R u48 Z2332 48),Z6940,(R u48 Z2332 48),(R u48 Z2332 48)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u27 Z531 27),Z4908,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),(R (R Z6213 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2592 u82 82),(R (R Z7129 u71 71) u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3578⟩,⟨⟨Z753,Z5135,Z753,Z753⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6600 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2802,Z2802⟩,Z3841⟩,⟨⟨Z1021,Z5507,Z1021,Z1021⟩,⟨(R u57 Z2067 57),Z6787,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),Z7647,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4196⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4732,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u18 Z1322 18),Z6053,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R u48 Z2388 48),(R Z7001 u104 104),(R u48 Z2388 48),(R u48 Z2388 48)⟩,Z3351⟩,⟨⟨Z608,Z4940,Z608,Z608⟩,⟨(R u94 Z1543 94),Z6309,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2680 116),(R Z7161 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3645⟩,⟨⟨(R u48 Z790 48),Z5209,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1788 u39 39),Z6682,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2843,Z7357,Z2843,Z2843⟩,Z3879⟩,⟨⟨(R u18 Z1107 18),Z5616,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u108 Z2157 108),(R Z6847 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3074 u52 52),Z7739,(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4436,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1168,(R Z5785 u56 56),Z1168,Z1168⟩,⟨(R u108 Z2263 108),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3160,Z7789,Z3160,Z3160⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4801 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),(R Z6110 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 Z2444 48),(R Z7036 u128 128),(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3439⟩,⟨⟨Z671,Z5061,Z671,Z671⟩,⟨(R u91 Z1586 91),Z6455,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2708 37),(R (R Z7197 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3724⟩,⟨⟨(R u18 Z884 18),Z5340,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u108 Z1859 108),(R Z6733 u71 71),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2926 57),Z7432,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z35,Z4548,Z35,Z35⟩,⟨Z1229,(R Z5959 u71 71),Z1229,Z1229⟩,⟨(R u37 Z2296 37),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3219,(R Z7842 u128 128),Z3219,Z3219⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4866 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1426 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2558,(R Z7077 u71 71),Z2558,Z2558⟩,Z3546⟩,⟨⟨Z724,Z5101,Z724,Z724⟩,⟨(R u94 Z1643 94),Z6562,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7254 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3811⟩,⟨⟨(R u91 Z967 91),(R Z5469 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1936 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2949 57),Z7474,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4680 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1252,Z6008,Z1252,Z1252⟩,⟨Z2348,(R Z6945 u128 128),Z2348,Z2348⟩,Z3277⟩,⟨⟨(R u91 Z555 91),Z4916,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1530 94),(R (R Z6224 u10 10) u74 74),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z2621 116),(R Z7135 u71 71),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3593⟩,⟨⟨(R Z771 u71 71),Z5167,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1735 u38 38),(R Z6608 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R (R Z7281 u10 10) u74 74),Z2806,Z2806⟩,Z3860⟩,⟨⟨(R u116 Z1033 116),Z5529,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u57 Z2083 57),(R Z6792 u128 128),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2981 121),Z7655,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4232⟩⟩,⟨⟨⟨Z179,(R Z4756 u8 8),Z179,Z179⟩,⟨(R u27 Z1365 27),Z6065,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2398,Z7007,Z2398,Z2398⟩,Z3372⟩,⟨⟨(R Z612 u74 74),Z4989,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u94 Z1547 94),Z6313,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2686 116),(R (R Z7166 u71 71) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3661⟩,⟨⟨Z808,Z5220,Z808,Z808⟩,⟨Z1814,(R Z6710 u128 128),Z1814,Z1814⟩,⟨Z2854,(R Z7362 u104 104),Z2854,Z2854⟩,Z3883⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),Z5650,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2181,Z6853,Z2181,Z2181⟩,⟨Z3105,(R (R Z7747 u104 104) u128 128),Z3105,Z3105⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1178 85),Z5805,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6892 u71 71),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3180 u30 30),(R Z7803 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4809 u8 8) u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z6138 u71 71) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 Z2451 48),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u48 Z2451 48),(R u48 Z2451 48)⟩,Z3456⟩,⟨⟨Z686,Z5073,Z686,Z686⟩,⟨(R u91 Z1596 91),Z6460,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2729 101),(R (R Z7228 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3760⟩,⟨⟨(R u18 Z896 18),Z5361,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z6742 u71 71),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u121 Z2932 121),Z7450,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4584,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1240,Z5966,Z1240,Z1240⟩,⟨(R u101 Z2310 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3258 u128 128),(R Z7852 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4882 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z6198 u10 10) u74 74),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R Z2562 u52 52),(R Z7108 u71 71),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3564⟩,⟨⟨Z732,Z5112,Z732,Z732⟩,⟨(R Z1657 u128 128),Z6578,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2781,(R (R Z7259 u10 10) u74 74),Z2781,Z2781⟩,Z3818⟩,⟨⟨Z989,Z5475,Z989,Z989⟩,⟨(R u101 Z1940 101),Z6770,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2953 57),Z7480,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4700,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6022,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2377 u112 112),Z6977,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3319⟩,⟨⟨(R Z586 u10 10),Z4924,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u94 Z1535 94),Z6258,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2630 116),(R Z7142 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3615⟩,⟨⟨(R Z775 u71 71),Z5184,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1760,Z6656,Z1760,Z1760⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7290 u10 10) u74 74),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3864⟩,⟨⟨(R u85 Z1073 85),Z5584,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2117,Z6823,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4252⟩⟩,⟨⟨⟨Z188,(R Z4766 u8 8),Z188,Z188⟩,⟨(R u91 Z1380 91),Z6077,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R Z7013 u104 104),Z2427,Z2427⟩,Z3380⟩,⟨⟨Z622,Z4996,Z622,Z622⟩,⟨(R u94 Z1551 94),Z6329,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2691 116),(R (R Z7176 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3689⟩,⟨⟨Z815,Z5235,Z815,Z815⟩,⟨Z1819,Z6716,Z1819,Z1819⟩,⟨Z2858,(R Z7374 u104 104),Z2858,Z2858⟩,(R Z3984 u8 8)⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),Z5684,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u108 Z2198 108),(R Z6860 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3117 57),Z7761,(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u71 71),Z5862,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2276,(R Z6898 u71 71),Z2276,Z2276⟩,⟨(R u94 Z3193 94),(R Z7810 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4822 u8 8) u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1401 27),(R Z6158 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2499 57),(R (R (R Z7051 u10 10) u71 71) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3465⟩,⟨⟨Z701,Z5079,Z701,Z701⟩,⟨Z1615,(R Z6538 u104 104),Z1615,Z1615⟩,⟨(R u101 Z2738 101),(R (R Z7233 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3784⟩,⟨⟨(R u18 Z904 18),(R Z5414 u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u101 Z1892 101),(R (R Z6748 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4608 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1244,Z5990,Z1244,Z1244⟩,⟨(R u101 Z2317 101),(R Z6931 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3263⟩,⟨⟨(R u27 Z515 27),(R (R Z4899 u8 8) u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u116 Z2578 116),(R Z7113 u71 71),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3572⟩,⟨⟨Z742,Z5121,Z742,Z742⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6584,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2795,(R (R (R Z7264 u10 10) u74 74) u128 128),Z2795,Z2795⟩,Z3825⟩,⟨⟨(R u18 Z1001 18),Z5496,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1996 101),Z6776,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2973 121),(R Z7487 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4180⟩⟩,⟨⟨⟨Z161,(R Z4716 u56 56),Z161,Z161⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6030 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u112 112),Z6996,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3331⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4932,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u94 Z1539 94),Z6274,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2675 116),(R (R Z7150 u71 71) u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3635⟩,⟨⟨(R u48 Z781 48),Z5193,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1765,Z6666,Z1765,Z1765⟩,⟨Z2837,Z7334,Z2837,Z2837⟩,Z3874⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5593,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2145 108),Z6842,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7680,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4268⟩⟩,⟨⟨⟨Z192,(R Z4771 u8 8),Z192,Z192⟩,⟨(R u91 Z1384 91),Z6083,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2431 u112 112),Z7024,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3386⟩,⟨⟨Z642,Z5000,Z642,Z642⟩,⟨(R u27 Z1564 27),Z6341,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2695 116),(R (R Z7182 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3696⟩,⟨⟨(R Z825 u112 112),Z5255,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6723 u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2898 116),(R Z7387 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R Z4000 u8 8)⟩,⟨⟨Z1137,Z5699,Z1137,Z1137⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨(R u121 Z3137 121),(R Z7770 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4355 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27228 ok27228)
