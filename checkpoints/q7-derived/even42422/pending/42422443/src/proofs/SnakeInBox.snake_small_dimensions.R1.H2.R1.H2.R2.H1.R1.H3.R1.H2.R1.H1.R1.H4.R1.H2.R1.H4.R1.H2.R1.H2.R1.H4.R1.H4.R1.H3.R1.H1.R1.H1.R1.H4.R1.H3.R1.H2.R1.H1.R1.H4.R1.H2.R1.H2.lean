import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s40953 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 3020234787) (lf 774704907478728732) (lf 3020234787) (lf 3020234787)) (node (lf 1613893) (lf 135798813884424) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 792711605111881742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 221195) (lf 107212853870620) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 6862900447727854010392) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679501) (lf 792721498770374688) (lf 1679501) (lf 1679501)) (node (lf 1859763) (lf 8781713116566119088160) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1116999920575774750) (lf 5838675991) (lf 5838675991)) (node (lf 134152768102578) (lf 1080966175619760156) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101141145) (lf 129749620490291) (lf 15101141145) (lf 15101141145)) (lf 2072821)) (node (node (lf 4228112411) (lf 1026927930309902400) (lf 4228112411) (lf 4228112411)) (node (lf 12953493661) (lf 9371954901322555981888) (lf 12953493661) (lf 12953493661)) (node (lf 7315693637) (lf 1071931485487497224) (lf 7315693637) (lf 7315693637)) (lf 3326235))) (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 900814493138354220) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 891811141905858572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368015970476) (lf 8781713106670514438158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81605370723245044522893318) (lf 16107307019) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040583343) (lf 7822257240352062128152) (lf 16040583343) (lf 16040583343)) (node (lf 130855776862350) (lf 1112518861070893088) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114357) (lf 1062946277673500720) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 8412471989217083588638) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 5903588682303826657288) (lf 14698569883) (lf 14698569883)) (lf 70927023808609)) (node (node (lf 1318945) (lf 963886881576763476) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 1144046260975550548) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012120989734) (lf 7231817308207136849932) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 12416589993) (lf 1144019868133081152) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 806229005224329230) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735759) (lf 882790194729222170) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 1008913529116033048) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783081) (lf 6641539521041959993372) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1062947930162167856) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1062958372301406278) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 900827139535339566) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639513) (lf 1080962878158569516) (lf 8120639513) (lf 8120639513)) (node (lf 6510305367) (lf 639585922467348488) (lf 6510305367) (lf 6510305367)) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 131956428505099) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 12013461584) (lf 12819226783) (lf 12819226783)) (node (lf 16712081637) (lf 8707655913298387664908) (lf 16712081637) (lf 16712081637)) (lf 3473723))) (node (node (node (lf 1188989886728839174) (lf 3219847) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1450157) (lf 138554572406908) (lf 1450157) (lf 1450157)) (node (lf 12175328519692063621130) (lf 720660606197432346) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507124990128) (lf 792721500716531744) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1946361875) (lf 963877533110681628) (lf 1946361875) (lf 1946361875)) (node (lf 8855301943827497320616) (lf 1080958479038251036) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108003719927611542) (lf 1071964475467087940) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816747)) (node (node (lf 10805813403) (lf 1135014320561684532) (lf 10805813403) (lf 10805813403)) (node (lf 1532059) (lf 9297996781644673400884) (lf 1532059) (lf 1532059)) (node (lf 6510223393) (lf 7231916385199915925512) (lf 6510223393) (lf 6510223393)) (lf 3293455)) (node (node (lf 123708011454621) (lf 138554572824700) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575585) (lf 1112496869227397128) (lf 12953575585) (lf 12953575585)) (node (lf 7449976939) (lf 1062926486464200716) (lf 7449976939) (lf 7449976939)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 6778429475) (lf 131951865495580) (lf 6778429475) (lf 6778429475)) (node (lf 1459221260487139394) (lf 1112473779751305228) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 7305793436785970806798) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988891270258698) (lf 94567664214060) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11142328850567594819598) (lf 6346436649659320827928) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 663631) (lf 882803943993278496) (lf 663631) (lf 663631)) (node (lf 8389599349) (lf 882802289357127728) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 878297596123529256) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 1080973872201269276) (lf 516119) (lf 516119)) (node (lf 1008923978503880856) (lf 130853897093200) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8658083951)) (node (node (lf 88521357615247) (lf 1135014321366990912) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980123805) (lf 9298276011418640646208) (lf 16980123805) (lf 16980123805)) (node (lf 15369789637) (lf 1071931486695702536) (lf 15369789637) (lf 15369789637)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1135001673762045996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 98415686582284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 7231844337501482516506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113810124972175) (lf 138551552508028) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715618958) (lf 9150422813661565763608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184723389923400) (lf 87969520574496) (lf 184723389923400) (lf 184723389923400)) (node (lf 16443547861) (lf 8781541999571487998020) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349897) (lf 878307491996762156) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 6862999530218191224862) (lf 2023575) (lf 2023575)) (node (lf 15101239501) (lf 630578719991365640) (lf 15101239501) (lf 15101239501)) (lf 70926889590849)) (node (node (lf 35736342749209) (lf 131955624009812) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 1135039062526099552) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 8781343810401557757964) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 12550791341) (lf 1035937875122503752) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 882803942785318926) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 891797393983979546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773261) (lf 131954482806808) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607919) (lf 1080950782456741916) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 96765614153776) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 130850474541136) (lf 2040053) (lf 2040053))) (node (node (lf 981871590655615122) (lf 1035935128356700206) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 1135039059036438572) (lf 16711622837) (lf 16711622837)) (node (lf 6510272543) (lf 7305604282303086018568) (lf 6510272543) (lf 6510272543)) (lf 3260681)) (node (node (lf 123705863954589) (lf 1135030264486920288) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 806222407751811080) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983273) (lf 882782498147827724) (lf 16711983273) (lf 16711983273)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (node (lf 1941677) (lf 6346382606463792283672) (lf 1941677) (lf 1941677)) (node (lf 1925325) (lf 792718200235491354) (lf 1925325) (lf 1925325)) (node (lf 2023669) (lf 7305793446681575456800) (lf 2023669) (lf 2023669))) (node (node (lf 5704687635) (lf 131951864864796) (lf 5704687635) (lf 5704687635)) (node (lf 8855301943827363070096) (lf 8264925057125391384604) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430150809) (lf 108857020432435) (lf 14430150809) (lf 14430150809)) (lf 2072701)) (node (node (lf 10805813389) (lf 954870335869190202) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 9150611980239078457396) (lf 16845856923) (lf 16845856923)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (lf 3227927)) (node (node (lf 123708011454609) (lf 1144050657881211000) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460897) (lf 1112497968739041288) (lf 12953460897) (lf 12953460897)) (node (lf 8255299691) (lf 7231817309306648477710) (lf 8255299691) (lf 8255299691)) (lf 3457353)))) (node (node (node (node (lf 9518817198302440800262) (lf 3162463) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6778429485) (lf 1008893187614048286) (lf 6778429485) (lf 6778429485)) (node (lf 8412634141899923931268) (lf 1112477078286237708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 882783600880680974) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095555379332) (lf 107214867136570) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040468655) (lf 9371702677753190219800) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 891811143248035872) (lf 7449731143) (lf 7449731143)) (node (lf 8389566565) (lf 891809488611885104) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 900827139132686376) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1080987066340999196) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 8590909520) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 115457138711704186634747966)) (node (node (lf 87421577519247) (lf 1008916280780783688) (lf 87421577519247) (lf 87421577519247)) (node (lf 16979959965) (lf 9371909869724328706120) (lf 16979959965) (lf 16979959965)) (node (lf 16443547845) (lf 7231763265011608305676) (lf 16443547845) (lf 16443547845)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 900818891184865332) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1062947927746248716) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182222) (lf 8781370839695903424538) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927828394321764486) (lf 878294296514854936) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622121) (lf 1080980469002698776) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 882802288551682096) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 107760730112068) (lf 991351) (lf 991351))) (node (node (lf 828750302635278472) (lf 1026927928967725100) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 9297969747952281223198) (lf 3825639465) (lf 3825639465)) (node (lf 14295867549) (lf 5682236760618164142088) (lf 14295867549) (lf 14295867549)) (lf 14167680482238152835136)) (node (node (lf 53328528777241) (lf 1008923977362178134) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 9372081019704308629600) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 7305631306099873546252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124076) (lf 1008923973939626070) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646729) (lf 98415820800014) (lf 1646729) (lf 1646729)) (node (lf 8855513644349823500462) (lf 1062934181703188506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 792721505079378060) (lf 878288799225069596) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106114751766673) (lf 6862945485923151052828) (lf 106114751766673) (lf 106114751766673)) (node (lf 2007253) (lf 107757508788275) (lf 2007253) (lf 2007253)) (lf 8389615707)) (node (node (lf 1286173) (lf 1144021519413788718) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 1080987067548958766) (lf 12416524441) (lf 12416524441)) (node (lf 8523538463) (lf 693629117995892744) (lf 8523538463) (lf 8523538463)) (lf 3244301)) (node (node (lf 106113677910161) (lf 1117018065000661092) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862469153) (lf 1112473779482869768) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711753897) (lf 891789697402585100) (lf 16711753897) (lf 16711753897)) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 7379400274593406222360) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 891811142845382682) (lf 1794243) (lf 1794243)) (node (lf 2007219) (lf 882793496485330976) (lf 2007219) (lf 2007219))) (node (node (lf 5704687645) (lf 1144021518205829148) (lf 5704687645) (lf 5704687645)) (node (lf 417827) (lf 7379508363183486566428) (lf 417827) (lf 417827)) (node (lf 16711868569) (lf 1062958370958917683) (lf 16711868569) (lf 16711868569)) (lf 1711438235534573676)) (node (node (lf 1302559) (lf 1116999922454822970) (lf 1302559) (lf 1302559)) (node (lf 16980123835) (lf 9298276004821570879540) (lf 16980123835) (lf 16980123835)) (node (lf 15772459235) (lf 8707745983091911983112) (lf 15772459235) (lf 15772459235)) (lf 3473689)) (node (node (lf 8265006124671624773776) (lf 756688309945958424) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 565315) (lf 135798813491208) (lf 565315) (lf 565315)) (node (lf 1941739) (lf 7231844330904412749838) (lf 1941739) (lf 1941739)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1315106070263595048) (lf 774711504548495400) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 56630687899719) (lf 1112485874379390988) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 891790800135438350) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 117660831580246) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 9371720692151699734552) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 98417028759584) (lf 7449731087) (lf 7449731087)) (node (lf 7852564533) (lf 1062946276331094064) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797335) (lf 1026927928699289640) (lf 2214797335) (lf 2214797335)) (node (lf 1564851) (lf 1117024659453181980) (lf 1564851) (lf 1564851)) (node (lf 745499) (lf 130853897240686) (lf 745499) (lf 745499)) (lf 140204243271870)) (node (node (lf 855771900802187414) (lf 131954818703432) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135012671697289372) (lf 9371972920119112007752) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 61029808365639) (lf 8781289767206029213708) (lf 61029808365639) (lf 61029808365639)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 900825488254632000) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 1112519959240359948) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 792718202181648410) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 79724190736521) (lf 878304192119652376) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369121227842879528) (lf 1117024659184746520) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698586323) (lf 891811144321777712) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 1062958370958999622) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 1135014320024813612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 6862999535715749363752) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266031145116) (lf 7305550239107557474312) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3252619)) (node (node (lf 10625756950164884652056) (lf 1135024766928781398) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 1144052859924365436) (lf 17114341567) (lf 17114341567)) (node (lf 16712081639) (lf 720652914783420428) (lf 16712081639) (lf 16712081639)) (lf 3522871))) (node (node (node (lf 40134925950983) (lf 3473785) (lf 40134925950983) (lf 40134925950983)) (node (lf 3288702989) (lf 1135030261064368224) (lf 3288702989) (lf 3288702989)) (node (lf 876611) (lf 1062927585371848718) (lf 876611) (lf 876611)) (node (lf 16175194349) (lf 1062934183045595162) (lf 16175194349) (lf 16175194349))) (node (node (lf 188435) (lf 878300893853155356) (lf 188435) (lf 188435)) (node (lf 132504104607913) (lf 6862963500321660567580) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839052823) (lf 1062957271447273523) (lf 5839052823) (lf 5839052823)) (lf 17114833147)) (node (node (lf 2214830093) (lf 1008913530995081268) (lf 2214830093) (lf 2214830093)) (node (lf 1414197357364863026) (lf 8264979113515059462196) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12913288357932064948254) (lf 720650712538939400) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3162383)) (node (node (lf 106113677893785) (lf 1117019164512288870) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705503264) (lf 806241099449761800) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1117019166727536808) (lf 1062926485121794060) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3293509))) (node (node (node (lf 7379454317793767399558) (lf 13087408139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 9150287705672744402968) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679557) (lf 1062947928685772826) (lf 1679557) (lf 1679557)) (node (lf 2056419) (lf 891800695740088352) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 963877533244899358) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 9150395794262824747036) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 1071965574978715718) (lf 16711852233) (lf 16711852233)) (lf 16980599021)) (node (node (lf 2214846487) (lf 900827140743299136) (lf 2214846487) (lf 2214846487)) (node (lf 12550774941) (lf 9371846814931498893376) (lf 12550774941) (lf 12550774941)) (node (lf 7315693667) (lf 8707754990291166740488) (lf 7315693667) (lf 7315693667)) (lf 3195163)) (node (node (lf 319523) (lf 1026904287588679704) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1112518859460280328) (lf 1614019) (lf 1614019)) (node (lf 1925347) (lf 8781370833098833657870) (lf 1925347) (lf 1925347)) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 3557105699) (lf 783712106733486108) (lf 3557105699) (lf 3557105699)) (node (lf 55531042054213) (lf 806222408020246540) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441399517284) (lf 8707655914397899292686) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 86871082819614) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899641358) (lf 8264852997332330070040) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906480269) (lf 806241101060374560) (lf 15906480269) (lf 15906480269)) (node (lf 1728691) (lf 1062937481580478496) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 1135014319085289502) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 9150422815860589019164) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 129754385449040) (lf 16711950489) (lf 16711950489)) (lf 2072813)) (node (node (lf 2080563215) (lf 1035935129564659776) (lf 2080563215) (lf 2080563215)) (node (lf 16980123829) (lf 1117024661869101120) (lf 16980123829) (lf 16980123829)) (node (lf 7852564549) (lf 74775381278728) (lf 7852564549) (lf 7852564549)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1026915282704957484) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 891789700019830796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298226494919463764140) (lf 1062927585975828494) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 16107307075) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040452239) (lf 7896044216647034552344) (lf 16040452239) (lf 16040452239)) (node (lf 53331750412361) (lf 1071944679626792992) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549861) (lf 1071953476928258096) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929289) (lf 1144021519011135528) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 9371702681051725103134) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 6493884492663606050824) (lf 16846119067) (lf 16846119067)) (lf 70927023808577)) (node (node (lf 18144022470681) (lf 1008922877850550356) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 9150621006130030886998) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 7305604284502109274124) (lf 16040911075) (lf 16040911075)) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 11879653513) (lf 954873081829687368) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 806232303759261710) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 8707745992987516633114) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97317584773263) (lf 1026927927625547800) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524493969) (lf 6862900449926877265948) (lf 97318524493969) (lf 97318524493969)) (node (lf 5704933445) (lf 1071955129416925232) (lf 5704933445) (lf 5704933445)) (node (lf 13872528070710259515448) (lf 1071965571556163654) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 954870335063883822) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (node (lf 8523620443) (lf 5903651732698609958920) (lf 8523620443) (lf 8523620443)) (lf 3178761)) (node (node (lf 88521357631641) (lf 131956428505155) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 806221308240166920) (lf 17114325167) (lf 17114325167)) (node (lf 16175112393) (lf 8781442889593360089100) (lf 16175112393) (lf 16175112393)) (lf 3506491))) (node (node (node (lf 9740205152083657170950) (lf 3375485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879686285) (lf 139654084034686) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 806232304564568090) (lf 1695949) (lf 1695949)) (node (lf 1007733) (lf 8707655924293503942688) (lf 1007733) (lf 1007733))) (node (node (lf 3556974611) (lf 1008913529384468508) (lf 3556974611) (lf 3556974611)) (node (lf 8855234388183685070992) (lf 9371720694350722990108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101255893) (lf 1112519962998456388) (lf 15101255893) (lf 15101255893)) (lf 17114816731)) (node (node (lf 10537361549) (lf 1144021519816441908) (lf 10537361549) (lf 10537361549)) (node (lf 2056379) (lf 7379562419573154644020) (lf 2056379) (lf 2056379)) (node (lf 8657838113) (lf 7305703361494888349704) (lf 8657838113) (lf 8657838113)) (lf 3326223)) (node (node (lf 106113677861009) (lf 139654083887171) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 891787497708085256) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742819) (lf 1071933685718958092) (lf 7315742819) (lf 7315742819)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 3557138473) (lf 1144000076923781148) (lf 3557138473) (lf 3557138473)) (node (lf 125908377247941) (lf 720652909616037900) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399468076) (lf 882783597659455502) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95118293082253) (lf 107213927612460) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 6862945483724127797272) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 882793495881351200) (lf 7449747535) (lf 7449747535)) (node (lf 8121131109) (lf 8707746005082144538672) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 878300894658461736) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 9371846795140289593372) (lf 319511) (lf 319511)) (node (lf 1117015867253227672) (lf 135805658841168) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023726655)) (node (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 12148121757) (lf 9372062987713613070400) (lf 12148121757) (lf 12148121757)) (node (lf 130307497681093) (lf 5682236762817187397644) (lf 130307497681093) (lf 130307497681093)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1144008873016803372) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 76973800554508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 7305631313796454940698) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 113811198713999) (lf 139647641436227) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 9297996766251510611992) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 98417029152800) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547829) (lf 891820486949388356) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780617) (lf 900827139401121836) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 8264952079822667284510) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980386005) (lf 8707493781512778776584) (lf 16980386005) (lf 16980386005)) (lf 70926889394241)) (node (node (lf 53328528793625) (lf 1117009268907638868) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 1144046261780856928) (lf 8523341883) (lf 8523341883)) (node (lf 15503777959) (lf 693631317019148300) (lf 15503777959) (lf 15503777959)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (node (lf 15772115117) (lf 131954818285640) (lf 15772115117) (lf 15772115117)) (node (lf 1646789) (lf 1112496869630050318) (lf 1646789) (lf 1646789)) (node (lf 140203773255855) (lf 8707755000186771390490) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97317584773257) (lf 1116999920173121560) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030849681) (lf 6346436651858344083484) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916741) (lf 135801498239024) (lf 14295916741) (lf 14295916741)) (node (lf 2039993) (lf 1071986462277091436) (lf 2039993) (lf 2039993))) (node (node (lf 981886983952629915) (lf 131954482987054) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526441) (lf 9150395804158429397038) (lf 12953526441) (lf 12953526441)) (node (lf 8523620383) (lf 693629114774667272) (lf 8523620383) (lf 8523620383)) (lf 3326217)) (node (node (lf 88521357598865) (lf 1144037463741677664) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862583857) (lf 639585921863368712) (lf 70922862583857) (lf 70922862583857)) (node (lf 16712081609) (lf 8707745985290935238668) (lf 16712081609) (lf 16712081609)) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218125) (lf 6420169582758764707864) (lf 15906218125) (lf 15906218125)) (node (lf 1695939) (lf 806241100657721370) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 882793493264105504) (lf 2056437) (lf 2056437))) (node (node (lf 3557007385) (lf 131954482839580) (lf 3557007385) (lf 3557007385)) (node (lf 1466419) (lf 8412499009715336232988) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 108863664291910) (lf 15101255881) (lf 15101255881)) (lf 70926889607277)) (node (node (lf 10805813389) (lf 1008913531397734458) (lf 10805813389) (lf 10805813389)) (node (lf 12953542837) (lf 9150620987438333214772) (lf 12953542837) (lf 12953542837)) (node (lf 7181492323) (lf 792708309798223880) (lf 7181492323) (lf 7181492323)) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 1144052856904466556) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288670369) (lf 74772159815688) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040960235) (lf 693632413309550606) (lf 16040960235) (lf 16040960235)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 1315079681447624738) (lf 1026907586123563038) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 8412670170696942895236) (lf 792710503654096908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 891790796914212878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401540) (lf 107215269789760) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 7379472332187444281368) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 891800695136108576) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 8707755012281399296048) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 8486529180390187106332) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 16576938064) (lf 1794139) (lf 1794139)) (lf 140204511772910)) (node (node (lf 105014032031887) (lf 1026930679290298440) (lf 105014032031887) (lf 105014032031887)) (node (lf 864793395117523100) (lf 8412724213885960978504) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 134706081079493) (lf 7305550241306580729868) (lf 134706081079493) (lf 134706081079493)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 3825606697) (lf 1008905282241953844) (lf 3825606697) (lf 3825606697)) (node (lf 44535120453701) (lf 1062926485860220940) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 720660611364814874) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837190414786694) (lf 878296495538143256) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416605737) (lf 1080981568514342936) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586579) (lf 882803945067020336) (lf 6107586579) (lf 6107586579)) (node (lf 1040503) (lf 8781713136357328388164) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 1035935128222482476) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 9371846796239801221150) (lf 3825639449) (lf 3825639449)) (node (lf 16980287645) (lf 5903597689503081414664) (lf 16980287645) (lf 16980287645)) (lf 3162371)) (node (node (lf 53330676293661) (lf 1026938375871692886) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 1144046262183510118) (lf 12953575611) (lf 12953575611)) (node (lf 16175128805) (lf 720652911562194956) (lf 16175128805) (lf 16175128805)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 128655344107682) (lf 1144031962760986710) (lf 128655344107682) (lf 128655344107682)) (node (lf 745551) (lf 135799216144398) (lf 745551) (lf 745551)) (node (lf 9372026984762365821102) (lf 1071941381092147226) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 792721505079378056) (lf 878294296783290396) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132504104607917) (lf 7379454319987958022172) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443416773) (lf 107764152664132) (lf 16443416773) (lf 16443416773)) (lf 8389615675)) (node (node (lf 2214830107) (lf 878307492533633076) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 9150611976940543574062) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12913288357932333449294) (lf 6493974564656153624584) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3260685)) (node (node (lf 123705863954577) (lf 1135032463510175844) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806208975238511067168) (lf 720650710592782344) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1117024664420122824) (lf 8707754992490189996044) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 8264843990133075312664) (lf 15906218125) (lf 15906218125)) (node (lf 1925315) (lf 1112497969947000858) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 891800692518862880) (lf 2056439) (lf 2056439))) (node (node (lf 1243022086335823890) (lf 878294296917508126) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 417811) (lf 8264952078723155656732) (lf 417811) (lf 417811)) (node (lf 15101239497) (lf 1062958375723958342) (lf 15101239497) (lf 15101239497)) (lf 1711436586065756268)) (node (node (lf 18144022454287) (lf 1135014320964337722) (lf 18144022454287) (lf 18144022454287)) (node (lf 12550840493) (lf 9371846811632964010042) (lf 12550840493) (lf 12550840493)) (node (lf 8634112179769926238370) (lf 8781532959386884407304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490073)) (node (node (lf 8265006124671624741008) (lf 774702708455473176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 581699) (lf 1062924286098300936) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 7305631307199385174030) (lf 16040943843) (lf 16040943843)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 900812294115098664) (lf 1368103) (lf 1368103)) (node (lf 56629748359175) (lf 882803942651101196) (lf 56629748359175) (lf 56629748359175)) (node (lf 9298240007368016167116) (lf 1062927584633421838) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067773902854) (lf 123158389719136) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745419407) (lf 6862999526919656341528) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 87968916832288) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 1071953475720052784) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797321) (lf 1035935127954047016) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1135039057962696732) (lf 1466535) (lf 1466535)) (node (lf 1794259) (lf 135805658988654) (lf 1794259) (lf 1794259)) (lf 70927023841401)) (node (node (lf 855771900802187406) (lf 1117002671837872200) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1135009372759752860) (lf 1144046260170244168) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 61029808136231) (lf 639588121490604044) (lf 61029808136231) (lf 61029808136231)) (lf 3522857))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218145800) (lf 1008911879311720512) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1477224663142154308) (lf 76974404296716) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203907735787) (lf 8707655920994969059354) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417992845) (lf 878307490654584856) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381430828) (lf 1135039057694261272) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698602707) (lf 1112497971423395888) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 1071965570347958342) (lf 2089207) (lf 2089207))) (node (node (lf 85232590831888008332066826) (lf 1144021519279570988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 1080973873006575656) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266031079580) (lf 639585919246123016) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3326211)) (node (node (lf 87046201075363972919820312) (lf 1144031966183538774) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325103) (lf 9372081032898448162936) (lf 12819325103) (lf 12819325103)) (node (lf 16175128777) (lf 7231916387398939181068) (lf 16175128777) (lf 16175128777)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 1144037460319125600) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 1112518859862933518) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 1071941382300352538) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221203) (lf 878307490923020316) (lf 221203) (lf 221203)) (node (lf 132503030800529) (lf 7084324429206577840156) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419007622332438) (lf 1062957276212330564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980599019)) (node (node (lf 1279039888305635340) (lf 1026927929504596020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957909018) (lf 8412553066105004310580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288354633530064926) (lf 8707583853505326350344) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3211535)) (node (node (lf 123705863938201) (lf 1135033563021803622) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 1112485874110955528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664419893416) (lf 1071933684510752780) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3342661))) (node (node (node (lf 7379454317793767399556) (lf 83572547936280) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 9297861658262689251352) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 1112518860668239898) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 1062937480238071840) (lf 2056403) (lf 2056403))) (node (node (lf 1677910035) (lf 1008913529518686238) (lf 1677910035) (lf 1677910035)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 1112519963132674118) (lf 14295834777) (lf 14295834777)) (lf 2072827)) (node (node (lf 2214846479) (lf 954870336271843392) (lf 2214846479) (lf 2214846479)) (node (lf 16980074669) (lf 1080987068756918336) (lf 16980074669) (lf 16980074669)) (node (lf 6778806341) (lf 8781541966586139164680) (lf 6778806341) (lf 6778806341)) (lf 3244315)) (node (node (lf 811043) (lf 131951597060120) (lf 811043) (lf 811043)) (node (lf 1630403) (lf 1071955126732570632) (lf 1630403) (lf 1630403)) (node (lf 2056427) (lf 720654014295048206) (lf 2056427) (lf 2056427)) (lf 3244369))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (node (lf 6778331171) (lf 900805697045331996) (lf 6778331171) (lf 6778331171)) (node (lf 1459212463588810818) (lf 1112467182681440268) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1639370194860933164) (lf 8781442890692871716878) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 147336437276682) (lf 107212988088350) (lf 147336437276682) (lf 147336437276682)) (node (lf 11142328850567662002214) (lf 9150296712871999160344) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 792721503333777440) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1071944680835235872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 1144021518340046878) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466983) (lf 9297996768450533867548) (lf 466983) (lf 466983)) (node (lf 16711753881) (lf 129750358917200) (lf 16711753881) (lf 16711753881)) (lf 2089087)) (node (node (lf 4228112399) (lf 131954483134528) (lf 4228112399) (lf 4228112399)) (node (lf 12953428125) (lf 1135039060378615872) (lf 12953428125) (lf 12953428125)) (node (lf 13134604257418382426180) (lf 8781713103371979554824) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 131952939237420) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 1112497969007476748) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007367613317292) (lf 1071934785230585870) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387271) (lf 16107724944) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 8264979098121896673304) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791076936) (lf 1071955128343183392) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 891820483728162884) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780631) (lf 878297596391964716) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 8264916051025648255006) (lf 1368215) (lf 1368215)) (node (lf 15101288661) (lf 7231754255613330292744) (lf 15101288661) (lf 15101288661)) (lf 70927023611969)) (node (node (lf 35736342749213) (lf 1026937276360065108) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 1144046261109768278) (lf 4362592287) (lf 4362592287)) (node (lf 15504007367) (lf 693631313797922828) (lf 15504007367) (lf 15504007367)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 1008916277358231624) (lf 12416524425) (lf 12416524425)) (node (lf 1646791) (lf 1112477078420455438) (lf 1646791) (lf 1646791)) (node (lf 132507191861423) (lf 8781532969282489057306) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88520417976457) (lf 131951596077067) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849705) (lf 8264852999531353325596) (lf 132503030849705) (lf 132503030849705)) (node (lf 7852433477) (lf 96765613596720) (lf 7852433477) (lf 7852433477)) (node (lf 1693419988264583224) (lf 1071986461069115472) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102815008776339) (lf 1008913530592428078) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 9371846803936382615596) (lf 12416622761) (lf 12416622761)) (node (lf 6510305311) (lf 6493947543058389352456) (lf 6510305311) (lf 6510305311)) (lf 3211529)) (node (node (lf 88521357631633) (lf 131956429316192) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325151) (lf 1112466082901360648) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 792710508821479436) (lf 16175112361) (lf 16175112361)) (lf 3522875))) (node (node (node (lf 1188989886728962057) (lf 3391869) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906250925) (lf 1144050654458658936) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 720660610760835098) (lf 1679555) (lf 1679555)) (node (lf 958563) (lf 8781442900588476366880) (lf 958563) (lf 958563))) (node (node (lf 5704458259) (lf 1026927927893983260) (lf 5704458259) (lf 5704458259)) (node (lf 8855301943827497320592) (lf 6641611578635998052380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150857) (lf 107764153057348) (lf 14430150857) (lf 14430150857)) (lf 17114816699)) (node (node (lf 10537361549) (lf 878307492936286266) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 9371846808334429126708) (lf 16845856923) (lf 16845856923)) (node (lf 70925010214945) (lf 792708306576998408) (lf 70925010214945) (lf 70925010214945)) (lf 3178773)) (node (node (lf 123705863905425) (lf 139654084452478) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953526449) (lf 891811141637423112) (lf 12953526449) (lf 12953526449)) (node (lf 8255283307) (lf 5903651735997144842254) (lf 8255283307) (lf 8255283307)) (lf 3375433)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (node (lf 6778363945) (lf 900806796556959774) (lf 6778363945) (lf 6778363945)) (node (lf 8412670172896167502018) (lf 806232303625043980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091627) (lf 8707745986390446866446) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552868493) (lf 107214061830190) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8412471985918548705304) (lf 12819243183) (lf 12819243183)) (node (lf 5436465167) (lf 1112496870838009888) (lf 5436465167) (lf 5436465167)) (node (lf 8121131093) (lf 8781532981377116962864) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 878304193193394216) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1080981568782778396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 8590590003) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8658083903)) (node (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980025517) (lf 9372081002112122585152) (lf 16980025517) (lf 16980025517)) (node (lf 16443613413) (lf 5903597691702104670220) (lf 16443613413) (lf 16443613413)) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 3288670247) (lf 900815592649981998) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 135799081926668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324271) (lf 720660608143589402) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113811198828687) (lf 139651064135806) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 1080973871932833816) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580936) (lf 87969521131552) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443416757) (lf 1062957271447371844) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 954870334929666092) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 8412526032412612132894) (lf 1515577) (lf 1515577)) (node (lf 15101239453) (lf 8781280757807751200776) (lf 15101239453) (lf 15101239453)) (lf 70926620958785)) (node (node (lf 53330676293663) (lf 1135023667417153620) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 6493974566855176880140) (lf 131407143526599) (lf 131407143526599)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (node (lf 102266259734690) (lf 1117002668415320136) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490495625) (lf 891811142040076302) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017742) (lf 8781541976481743814682) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 720655664502898824) (lf 1135014318682636312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106114751766697) (lf 6420223628153316507676) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 891820490371940420) (lf 14295916741) (lf 14295916741)) (lf 2056315)) (node (node (lf 981886983818403986) (lf 1116999921649516590) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 9150422825756193669166) (lf 12953526425) (lf 12953526425)) (node (lf 6107619359) (lf 8707556831907562078216) (lf 6107619359) (lf 6107619359)) (lf 3178765)) (node (node (lf 106113677910169) (lf 1035953271707844708) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862583841) (lf 1112467182413004808) (lf 70922862583841) (lf 70922862583841)) (node (lf 16712081577) (lf 8781532961585907662860) (lf 16712081577) (lf 16712081577)) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 6641530511643681980440) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 882803943590625306) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 8707745996286051516448) (lf 2007267) (lf 2007267))) (node (node (lf 5704491033) (lf 1116999920441557020) (lf 5704491033) (lf 5704491033)) (node (lf 434227) (lf 9150368772665060474908) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 108859637760070) (lf 16711950551) (lf 16711950551)) (lf 14020102025499227619436)) (node (node (lf 1319069) (lf 1026927929907249210) (lf 1319069) (lf 1319069)) (node (lf 12953542829) (lf 1135039059573309492) (lf 12953542829) (lf 12953542829)) (node (lf 106993846205060452603936802) (lf 7305793433487435923464) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 702645114417414168) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 869299194036617376) (lf 98415418146824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906726115) (lf 8707556835206096961550) (lf 15906726115) (lf 15906726115)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 1315106069726691362) (lf 131951999713310) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 8412670172895966150788) (lf 806241099718197260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091565) (lf 8707754993589701623822) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828892453732493) (lf 109964250185800) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015240155279) (lf 8412490000317058220056) (lf 105015240155279) (lf 105015240155279)) (node (lf 909391) (lf 1112497970349654048) (lf 909391) (lf 909391)) (node (lf 8389566517) (lf 8781541988576371720240) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 963877533915988008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9298185919634883772444) (lf 1515671) (lf 1515671)) (node (lf 745555) (lf 1071986465699643500) (lf 745555) (lf 745555)) (lf 1148555360443678910)) (node (node (lf 7010483411371519295630) (lf 1035937878545055816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671697354924) (lf 1080987069293789256) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1099008066820260036) (lf 639588118269378572) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 3288670217) (lf 131953476108340) (lf 3288670217) (lf 3288670217)) (node (lf 40136939708425) (lf 1112518859728715788) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538449985582) (lf 7231916395095520575514) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11215908654132681343016) (lf 1080987066072563736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102157552558725185994768402) (lf 882802291974373424) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974951) (lf 1062957272789778500) (lf 974951) (lf 974951))) (node (node (lf 17044376608787) (lf 131954482970668) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120639541) (lf 1144046257351671838) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266031145164) (lf 6493893499862860808200) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3195139)) (node (node (lf 53330676293657) (lf 131955758227542) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 1135043461646352504) (lf 12953575599) (lf 12953575599)) (node (lf 16711999717) (lf 8707583855704349605900) (lf 16711999717) (lf 16711999717)) (lf 3473719))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344124066) (lf 131956428898400) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 1062927584633184270) (lf 876623) (lf 876623)) (node (lf 9372026984762097385646) (lf 84670985928730) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 792721505079361672) (lf 878296495806578716) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 8486258964412544385052) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443416773) (lf 107760126132292) (lf 16443416773) (lf 16443416773)) (lf 8523833451)) (node (node (lf 18143888236557) (lf 900827139937992756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 7379535397975390371892) (lf 1531963) (lf 1531963)) (node (lf 12913153246644708950046) (lf 7231844327605877866504) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3293453)) (node (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705568816) (lf 806232303356608520) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1117024664420122792) (lf 8781541968785162420236) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 8486204919017992585240) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 98416626106394) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 8707755003485306273824) (lf 2023651) (lf 2023651))) (node (node (lf 1243039678521868306) (lf 878307491057238046) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1482931) (lf 8412526031313100505116) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 1062958371697426502) (lf 16711950549) (lf 16711950549)) (lf 1711438235534524524)) (node (node (lf 2214846491) (lf 1144021520219095098) (lf 2214846491) (lf 2214846491)) (node (lf 12550840477) (lf 8265042170506912530496) (lf 12550840477) (lf 12550840477)) (node (lf 1876069) (lf 882780302345797640) (lf 1876069) (lf 1876069)) (lf 3522841)) (node (node (lf 8265006124671490523280) (lf 900803498022076440) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 680003) (lf 1062947927477813256) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 720654011073822734) (lf 16846282987) (lf 16846282987)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 131952670801960) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 1112496869495832588) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167084) (lf 1071934784022380558) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 125357412974692) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040452263) (lf 7379508360984463310872) (lf 16040452263) (lf 16040452263)) (node (lf 13893165199) (lf 135800424103968) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 96765613834288) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 131954482937896) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 1144046257217454108) (lf 1466519) (lf 1466519)) (node (lf 2056411) (lf 5239505895649074839560) (lf 2056411) (lf 2056411)) (lf 70927023841377)) (node (node (lf 855771900802154638) (lf 1135017070347386952) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135012671294636188) (lf 9372062992111659581512) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 13208400242012121219110) (lf 5903651734897633214476) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 11879653543) (lf 131954281414720) (lf 11879653543) (lf 11879653543)) (node (lf 1477220814650114056) (lf 98415686975500) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203907735783) (lf 792718205402873882) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 900827138058944536) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381414440) (lf 1144046256949018648) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134419) (lf 98418102501424) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 108860241739846) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897477251082) (lf 878300895061114926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 9371846801737359360040) (lf 3825541145) (lf 3825541145)) (node (lf 1135026967093543068) (lf 8707502788712033533960) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3514795)) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 98415686901772) (lf 12819325087) (lf 12819325087)) (node (lf 16175128745) (lf 7305703363693911605260) (lf 16175128745) (lf 16175128745)) (lf 3391803))) (node (node (node (lf 1188972293469052934) (lf 3539321) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926672416781) (lf 131956697333860) (lf 59926672416781) (lf 59926672416781)) (node (lf 745483) (lf 1071955127135223822) (lf 745483) (lf 745483)) (node (lf 16175194289) (lf 7231916398394055458848) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 900827138327379996) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 7822194192156302082076) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 1062957272185798724) (lf 14430134471) (lf 14430134471)) (lf 16980599003)) (node (node (lf 88521223397517) (lf 131954483036212) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564859) (lf 8486340042399976734772) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 8781370829800298774536) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 106113677893777) (lf 1144040762276560998) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806492703664302850080) (lf 882780298319126536) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1117024664285675688) (lf 76974404534284) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3162439))) (node (node (node (lf 106507) (lf 107212585435160) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 9371648634557661675544) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758931085) (lf 1071955127940530202) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 1071944679627030560) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 108863664685126) (lf 16711852185) (lf 16711852185)) (lf 16980549869)) (node (node (lf 4228128799) (lf 963877535526600768) (lf 4228128799) (lf 4228128799)) (node (lf 16980074653) (lf 9150593972437638709312) (lf 16980074653) (lf 16980074653)) (node (lf 64328745918533) (lf 891787501600555016) (lf 64328745918533) (lf 64328745918533)) (lf 3277083)) (node (node (lf 1368227) (lf 1143997877900525592) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1112519958971924488) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 7231916388498450808846) (lf 1941613) (lf 1941613)) (lf 3260753))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 6778363939) (lf 1026906486611935260) (lf 6778363939) (lf 6778363939)) (node (lf 1459221259681833026) (lf 806229005090111500) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1639378441399517228) (lf 792711608333107214) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 147337511018506) (lf 107213659177000) (lf 147337511018506) (lf 147337511018506)) (node (lf 91277957943850287122137102) (lf 9297870665461944008728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 882793492458659872) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 7305793455477668479024) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 878296496611885096) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 1080969474154692636) (lf 466967) (lf 466967)) (node (lf 1117015867253227720) (lf 135805524607056) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8658083963)) (node (node (lf 88521357615255) (lf 1116999922857476160) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123821) (lf 1144046259633373248) (lf 16980123821) (lf 16980123821)) (node (lf 15906676963) (lf 1062924287440945160) (lf 15906676963) (lf 15906676963)) (lf 3178785))) (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 1116987275252531244) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 76971183071244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 6493974574551758274586) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 136352529252472) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 8412553050711841521688) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076936) (lf 1071944680231256096) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 8707755023276515573828) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 878300894926897196) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 1080958479172468766) (lf 2023591) (lf 2023591)) (node (lf 14698586269) (lf 7305541231908302716936) (lf 14698586269) (lf 14698586269)) (lf 70926889590881)) (node (node (lf 53328528793629) (lf 1035944475614822484) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 1117024664016584800) (lf 4228341807) (lf 4228341807)) (node (lf 16040911047) (lf 8707556834106585333772) (lf 16040911047) (lf 16040911047)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802173576) (lf 1026930675867746376) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 806241099852414990) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485231) (lf 882790197950447642) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316510998665) (lf 131951596429336) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783057) (lf 8486213928416270598172) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531287650685304900) (lf 98418102894640) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693423836756623416) (lf 129750962896976) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 837756402579759250) (lf 1026927929101942830) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 1080987067414741036) (lf 12416622745) (lf 12416622745)) (node (lf 8523620439) (lf 7231817306008113594376) (lf 8523620439) (lf 8523620439)) (lf 3227913)) (node (node (lf 106113677910173) (lf 1117015865977405536) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 639585917299965960) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 7305793435686459179020) (lf 16711983305) (lf 16711983305)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417357) (lf 5829873772398985314328) (lf 1417357) (lf 1417357)) (node (lf 1794253) (lf 1112477079225761818) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 792721503937757216) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704491027) (lf 1035935127148740636) (lf 5704491027) (lf 5704491027)) (node (lf 8855301943827497287824) (lf 6862972507520915324956) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868629) (lf 135802840416324) (lf 16711868629) (lf 16711868629)) (lf 9372081034554964132026)) (node (node (lf 1286299) (lf 900827140340645946) (lf 1286299) (lf 1286299)) (node (lf 12819325083) (lf 9298167918430513791028) (lf 12819325083) (lf 12819325083)) (node (lf 1843361) (lf 8707655911099364409352) (lf 1843361) (lf 1843361)) (lf 3227925)) (node (node (lf 123708011454617) (lf 1135043458626453624) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526433) (lf 891787500996575240) (lf 12953526433) (lf 12953526433)) (node (lf 7449960547) (lf 6493947546356924235790) (lf 7449960547) (lf 7449960547)) (lf 3408201)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 6778429481) (lf 963857191340261406) (lf 6778429481) (lf 6778429481)) (node (lf 7822338331541218279556) (lf 720652914179440652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639725) (lf 8781532962685419290638) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907479523460) (lf 107214464483380) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702671) (lf 1080956279746527256) (lf 11879702671) (lf 11879702671)) (node (lf 647239) (lf 891800691847618592) (lf 647239) (lf 647239)) (node (lf 8121131061) (lf 882802292578353200) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 8486511165991677591580) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 12013535312) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8523833455)) (node (node (lf 105014166282383) (lf 963880284506996808) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980025501) (lf 1080981571735568456) (lf 16980025501) (lf 16980025501)) (node (lf 15906676933) (lf 6493893502061884063756) (lf 15906676933) (lf 15906676933)) (lf 3195173))) (node (node (node (lf 107761535877253) (lf 3539303) (lf 107761535877253) (lf 107761535877253)) (node (lf 2751782921) (lf 131953073455150) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 1062926485121556492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 8707583863400931000346) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 783713206245908614) (lf 878287699444989976) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622125) (lf 9371846792941266337816) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 135800424497184) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 1071964470836330564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 1008913530458210348) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 9150395795362336374814) (lf 4362543157) (lf 4362543157)) (node (lf 16980385949) (lf 630578723212591112) (lf 16980385949) (lf 16980385949)) (lf 14167680482238421270592)) (node (node (lf 35736342732825) (lf 1144030866671910996) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 7231844329804901122060) (lf 131407143297191) (lf 131407143297191)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 128654538801314) (lf 1144024266179592264) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490495625) (lf 1112497969141694478) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017710) (lf 891797397205205018) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 792713258540826760) (lf 1144021517937393688) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030833321) (lf 6641584557038233780252) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745093) (lf 1112497972765573188) (lf 1745093) (lf 1745093)) (lf 8523849851)) (node (node (lf 981886983952621714) (lf 1135014320159031342) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 9371846805035894243374) (lf 16711688377) (lf 16711688377)) (node (lf 8523571231) (lf 8781343808202534502408) (lf 8523571231) (lf 8523571231)) (lf 3195149)) (node (node (lf 123705863954585) (lf 131956697751652) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862534705) (lf 806229004821676040) (lf 70922862534705) (lf 70922862534705)) (node (lf 16174882985) (lf 882782501369053196) (lf 16174882985) (lf 16174882985)) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 6862891440528599253016) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 1112496870435356698) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 8781532972581023940640) (lf 2007251) (lf 2007251))) (node (node (lf 5704687641) (lf 1135014318951071772) (lf 5704687641) (lf 5704687641)) (node (lf 483379) (lf 6862999529118679597084) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 135802974240838) (lf 15101255833) (lf 15101255833)) (lf 1711438235534573684)) (node (node (lf 1286285) (lf 131954483085370) (lf 1286285) (lf 1286285)) (node (lf 12953542813) (lf 1144046258828066868) (lf 12953542813) (lf 12953542813)) (node (lf 15504023779) (lf 882780299124572168) (lf 15504023779) (lf 15504023779)) (lf 3424537)) (node (node (lf 8265006124671624773784) (lf 711652313672171544) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1597507) (lf 74774777298952) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 6493974567954688507918) (lf 16846266603) (lf 16846266603)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 1335429) (lf 1335429)) (node (lf 1315106070263595042) (lf 1144001176435408926) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 1630279) (lf 792710508217499660) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 8781541969884674048014) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707908) (lf 116561319952468) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131404458762415) (lf 1080958478769815576) (lf 131404458762415) (lf 131404458762415)) (node (lf 647183) (lf 87966299349024) (lf 647183) (lf 647183)) (node (lf 7852564565) (lf 891809491833110576) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9150620974244193681436) (lf 2023609) (lf 2023609)) (node (lf 1007707) (lf 1112519965682810988) (lf 1007707) (lf 1007707)) (lf 140204511772862)) (node (node (lf 720663361889681550) (lf 131954817695755) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1135012671697354908) (lf 9371954905720602493000) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892455) (lf 8707502790911056789516) (lf 1892455) (lf 1892455)) (lf 3375401))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 3825541129) (lf 1008908580776837178) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 1071955127001006092) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 7305703371390492999706) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837191354310790) (lf 878300893584719896) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11215908654132681343016) (lf 9298167903037351002136) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 1112496871911751728) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 1071964472044535876) (lf 974935) (lf 974935))) (node (node (lf 32437673631771) (lf 1116999921515298860) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 1080958479843557416) (lf 4362543145) (lf 4362543145)) (node (lf 1008926177527169180) (lf 7231763262812585050120) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3227907)) (node (node (lf 10625612834976808796184) (lf 1117010368419266646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 1144050660901109880) (lf 12953575583) (lf 12953575583)) (node (lf 15504023721) (lf 8781370831999322030092) (lf 15504023721) (lf 15504023721)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1117015862554853472) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 1062947927880466446) (lf 647179) (lf 647179)) (node (lf 9372022478413690945710) (lf 8781713113267584204826) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 9371702679952213475356) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 135802840023108) (lf 1761367) (lf 1761367)) (lf 8523833403)) (node (node (lf 1946378253) (lf 954870335466537012) (lf 1946378253) (lf 1946378253)) (node (lf 1414164371814629402) (lf 7822257255745224917044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357932333383710) (lf 7305631303900850290696) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3326221)) (node (node (lf 88521223381137) (lf 131956831969382) (lf 88521223381137) (lf 88521223381137)) (node (lf 11806492703664705568800) (lf 1112477078017802248) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080990369708572840) (lf 891789700623810572) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3227973))) (node (node (node (lf 7379454317793297612932) (lf 3309953) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 1080949682676662296) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398220994) (lf 135800021450778) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2023603) (lf 8781541979780278698016) (lf 2023603) (lf 2023603))) (node (node (lf 1243039680132513810) (lf 954870333990141982) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1532083) (lf 8486313007608072929308) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 1112518863621029958) (lf 15101239449) (lf 15101239449)) (lf 16980599021)) (node (node (lf 18144022421519) (lf 900825483422752832) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980074677) (lf 8412616123096857378880) (lf 16980074677) (lf 16980074677)) (node (lf 59930162520133) (lf 891787498379329544) (lf 59930162520133) (lf 59930162520133)) (lf 3162395)) (node (node (lf 1335331) (lf 1008889889079164952) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 1062924286836965384) (lf 811075) (lf 811075)) (node (lf 1958123) (lf 8707583856803861233678) (lf 1958123) (lf 1958123)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 1144006673993547816) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 891789696731340812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855504637150434525356) (lf 78073916162062) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 126456924602470) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819226767) (lf 9371756720948718764056) (lf 12819226767) (lf 12819226767)) (node (lf 16040714383) (lf 1062947929088426016) (lf 16040714383) (lf 16040714383)) (node (lf 16712114389) (lf 8781713125362212110384) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825410057) (lf 1116999921246863400) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 9298275991627431346204) (lf 1564839) (lf 1564839)) (node (lf 1794203) (lf 5682227753418909384712) (lf 1794203) (lf 1794203)) (lf 70927023841345)) (node (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 9372081006510169096264) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 6493947545257412608012) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3260783) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 1116998270368809024) (lf 11342766217) (lf 11342766217)) (node (lf 1477224663142154248) (lf 135799082319884) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132507192058031) (lf 7305793443383040573466) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520417992841) (lf 954870333587488792) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524526737) (lf 9298275989428408090648) (lf 97318524526737) (lf 97318524526737)) (node (lf 8043744303020015894674) (lf 135801497845808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8781713137456840015942) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957988797898440714) (lf 878307492130979886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 9371954888128416448552) (lf 8120639529) (lf 8120639529)) (node (lf 1135030265628426396) (lf 8781289765007005958152) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3547567)) (node (node (lf 10625756967207516225560) (lf 1035951072684589152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 135801497608240) (lf 17114325179) (lf 17114325179)) (node (lf 16711999657) (lf 792710505600253964) (lf 16711999657) (lf 16711999657)) (lf 3440955))) (node (node (node (lf 1188989885655097350) (lf 3187075) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 7315234829) (lf 136355549151352) (lf 7315234829) (lf 7315234829)) (node (lf 876555) (lf 98415821193230) (lf 876555) (lf 876555)) (node (lf 16175177905) (lf 7305703374689027883040) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 8264916049926136627228) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430036119) (lf 1112518863486812228) (lf 14430036119) (lf 14430036119)) (lf 16980598971)) (node (node (lf 10805813403) (lf 1116999922052169780) (lf 10805813403) (lf 10805813403)) (node (lf 12819325083) (lf 9150422829054728552500) (lf 12819325083) (lf 12819325083)) (node (lf 8657838161) (lf 720650715760164872) (lf 8657838161) (lf 8657838161)) (lf 3260687)) (node (node (lf 123705863938193) (lf 136355549569144) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575601) (lf 882803942382665736) (lf 12953575601) (lf 12953575601)) (node (lf 1925227) (lf 8781713105571002810380) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 122891) (lf 85771571191836) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 1941709) (lf 98416626499610) (lf 1941709) (lf 1941709)) (node (lf 1859795) (lf 87969520812064) (lf 1859795) (lf 1859795))) (node (node (lf 1677910023) (lf 131954482855966) (lf 1677910023) (lf 1677910023)) (node (lf 466997) (lf 8486340029205837201436) (lf 466997) (lf 466997)) (node (lf 16711950537) (lf 135802974634054) (lf 16711950537) (lf 16711950537)) (lf 16980549869)) (node (node (lf 2080595983) (lf 1008913531800387648) (lf 2080595983) (lf 2080595983)) (node (lf 12953493677) (lf 9298167925027583557696) (lf 12953493677) (lf 12953493677)) (node (lf 7852630117) (lf 1062924286098538504) (lf 7852630117) (lf 7852630117)) (lf 3293467)) (node (node (lf 1859747) (lf 756690508969213980) (lf 1859747) (lf 1859747)) (node (lf 1859779) (lf 98415418540040) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 7305703364793423233038) (lf 68726792478821) (lf 68726792478821)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p40953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c23b50118a3a40427e0c4791f811dde06d807d010a1d3442f87771ec9413e231846d0a6d0f8e06181891e4a07c400d80dd07c60fac057904d85260caa421c8191085412e2c485910d0941261fc84cf0829080e384863481e7080c0794f9f893e3e7a823c0c9090240da822c0cb00f7114403d473984be160439c50438dbe094a820c07f0e8a1d6c02f809b022e05c40f65035808a40d281fc3e3052e0b9a81ec5970bad40ee2678508a0730324240816b206f098c04a502780fa409a815c0c5205540d6023832aa06703242408faaa063178431a4f2388f20324791479f861a1ecc42b879f050940be37485130a6940b678e8604a05712040b590298052024280fc433203e12a23a5c7c70e95409e80f901ca04b11e4791502389ae045c284502182c23c9280fc7f90e9e021280ec4370951406e2af84aaa03309d4127407b8256090c03cc079002601ea80bc5f70522093a77bc30d0cce3bdc3d85015809a0a94059501383220caa808c51b0d093f462478fd0a01f091419547b9861a1f443dc477990c21de27e4c5f91f914036195804d053602da805c5dd0bb615bc2d84f5b87f211e4227802b1eb540263a2874f90c21d3a803c3fd08ed401608d805ea00725fc4c58721130d40063218fbc9fff006c0584ffd8dc63b6a7fdc6cb0a213fe614f832a94830a8c76b4a3f948228ec3908a3e9fef1ddc07a885f0ec93fd62fd86849fe717dc12847ad8f8e1eb27efc4b70d09212642486669fab0a8c2fb8fd483771ddc7ef81ba906720cc43087f89fe3130429e4fef88f20fe429a84d5099a3f5a7f6c0f70ecf213c3b34feb8eee217c3e94fe987fe17e423b4fe78bf63f962fc86849fc706dc7f0c7771fbf217c3c34fdd808602e40594fdb85463efa7ecc043005202e403a478d8f8e1e327ebc4770be717d42f986849fab095400e80b69fa70fe4015844d08213f4624484951d753f3e24484971c253f3601184769f970d541294fc983fe09527e3c8d103a2236a7e2c3ff0d093f0e08d805c9ec30574048846702911d5e00a814c88af1f1c3ab445388ae114c7b04fc1899e14da3c5c8410f153efe2fb86529f7b17dc12a802508ed3eee05d8fad002602c27dcc5f708ed3ede05a80b71f6b010c06a4fb3808602e40584fb1808602fc0584faf8bee09527d6c48101763eae0b580909f5311547cc4fa788d2118c2d38fa58cba19427d1c16d03e93e860618f9f853202ca7cec0870e9a217c3bb81571ec13e6e1b0814a9eb305547c280db1eb11df6420877c9f333e4c0434f9788ca3e5617d82f9004d3e4e77186069f2308d41094f8f8b4e110c2154f8d84560af27c5c2a301651eae40c87aa9f1300547c3c483012d3c3623f8f0c9f0b01f40ac80849f0706340c7832a9d9b087c7664f8181123b8c3024837903220da7bfc47d012d1c4e35d87129efb190431d84769e7b1aec1df8f3c9ef7017c3acc75910be1d0a7bcc3150622067a3fac7f508c13dde3ea87f89eeb021c7b9c4a71ee31d5c3e388009edf021c3a880610e8f213c3a34f6d8eb63dae43088329ed31734287435b85de04dc1ad4f6785de0d6a7b2c51902fe04ea7b1c32107d93d8606d813a9ebf3d4c0434f5d8eb61f5643087d49eb7133c2074f5982763d5e773874c9eab02142028f538eae1f1c3ed4f519022217c3fb486f8d6a3b323e7c7cf0fa221b23ddc86f0f753d3e2c386849e9b040c25784da8e2f1aec38b832109c13d2e09580729e9304ac0f74f4789921a1279fc3c30ca1202679f88089e8b1a9c1804f438d761b64389480790ce201a7a0cdb11b5e10cc6d947af861a1b143d78f3f90de21420cdc33f0d62066a3ccc8450f31215642b8854833708ec3628799108a21620cbc1970642066a3c4c1b90e9e21843c4473f8e7e1f3a423c3b907d91f361e987cd02411dbe42b876e905b211441647418e82211c3334f3d8dca1c5a79dc7410f5e0c32414c86f10513bd61868ef50ed51f363b788570f991dc619e823b02421e6442287709e731aac1804f378f920f4a79ac451025601da3b9c43317c91cf639e87729e670bdc35d86e50d090c0617a83009e630e9c797c6d306b13cb622880749e5721bc4044f298db21c52793cd291a4a10cc6934f258a3e05225dacb83176a1c7c5db4f2382d63c8601680909e3f0ee438b4f1d906a1f5e42787d69dab00b476a4f1b850e3c66186879f10ae1eca215c3fb08553c5e016847d01251e8642287a09e2b09640438f1385721d3c43087a69db302c4059807500e604441e083511db13c4614886508e73021c3a887390fae101a787c3f10b02101a786c5f108ed3c2e2f584769e1309ac30f4f078fb21e4e40c87929e0b0d7c0c581469e0709f404e4ee19dc2021e03e80869e0308d421a8eff8072018204ec07f01393bf614780b29df7007400b824300e93be61a683ec9def219c42447dd90be1f7277ac86f0f5d3bce012801d0b4e10aa778c03f01393bbe1e28eed8db23b6a775c74d1dd3217c3ac412382460caa773c85f0eed3b963bc88610eb53b8e41b88190ea93b8610a87510f23213c3c84edf860e0c241eb4edd87420d6617783589db71aec38b4ed98d7a08941954ed7893e02da76ac47d08210f6e1d281ad07b5192635d86491da7089c2d84ed1848208f41954ba38d6a1adc5d14b4d87420e8c5a64ecf865e0f52766c5690b39) (ReplayFast.packedGroup 6 0x5648bbc5e1109503ce0798732a29305648a45175854e3eda8b9c04b009a0caa809c1932025445e88b8476a2934524042517180e645c403b4fe19fc206e28b8c24301a145be79d8797047545b632985b30cad45ae3c5875ea2d3163c206516780a60caa8b2cee922a3125c8a8445382e6114c04d516381b603d28b0c5f104ca197c30f515fa2961d6a8aec03f092645428adc03f092605cc0aa915981363bac04251578bc218128aac5350dd2182a8a9c5e10c0545460bd809aa29f046c4f6514d8066017a88dd11b0109452e3a78f84a2931d448a3c7472009451612782530446450e1dd82a8a27b120c89e5141849e005c04b513f80520314048513d84d6025a89dc0bb227309ac04a5137890603241388094a26b096404351338dee1a1488b85a5041307fc2b940f7841203da898c4d7098214327cec17f1f3944be88c8ef0a25b0a2c127512b892e05fc04f51299e761dac0905127817e127c80a8f831f61449605f80432247127c7c551218aba07b288fc51921cd44762b381ec9f43127c7d0511b9ea6101a88cc75b0e9e021a88bc5ef222b17b4342511381b6055c4135111884209d42cb8650a21f115c3fa510d8bde17b4094510ba0221a142f78476a2130a8c12a51078f6e204a882c52306d20532881c22b00c14406132861ea0db17ac24d865920d943fe3ac805ca1c3125c87050fd892e4182871c259046a438c77f50fb84b208d47b750f98be2099412750f7809e12740618ecf01660a4c7c183eb025a07d287ac3a5056943ce0c480b6a1e3148434250ef8186418c14c9015031e06347c18ed107d60b9a876c47f0c3643ae37e90078dee40448038684a1d311fc2c68587202214ec29b86f71e8d439e0ab908ca1cb096478090e3a012021a85ad0b5010d43860bf809aa10709640438eeb2105437e1358092a1bb127c7d950db89363d3286cc4d70a11417e23d858f20bd435e7758ef0a1ab17c413290aea1a71d3c04450d18e9a02227a7c2351e290efe1df86e50e2920b62c68f4e8f6320b43d850cf8162012c19550cd8bd6196c30f50cb8cbe1882864c4992105431e06d90c58eb6430e3bc8826a1831df423050bf8bd6196430f50bda0ae1012094c4cb09a61a12091c129024542ee3ed8457010942e62188f4aa16f1d3404250b5886a3bfc859c20d080d42c63ee8742a15f11ec32f858f0c3d42b6774809aa157159c29d50a984560ae2853c01b00e542961319016a1473cf432b50a18b4e109a84fc2150f2220d4302509d83ee3eba84dc411081e132c35485890d09426604e90978ec21eac15c50959dca0282849c049004d42460fb8fcaa11f415c203508d81b604ea845c4630121422621a8404a10f04ac03c4f2188fa3c82842c2631e2d420e0198f02a1031ef43e5507f88da0a3c05a507d893a013c83dc275016d21d63e28874a0f3005c127507783061ee283ac0db027d41ce33387c506b1406680c8ef0a0e317dc837c49b20db169c328506b8066026a834c2990169419e12e8086a0cb126c214506381860a6424f80b484130824399506180660272813c46f049d407624e804f1f151f3e3e786ee9fb7127402780b69fab0cac7c7c5a904513e0613e8ef09ecb05fc413800301353d662f0827d0c693d56222842a9e9b169c2154ed9809e1f42767c49d009e02c2766c0330e9a3ba404e487788f2417a433c17110cb14647ce486186aa217e24f8fd490af010c76c484f80fa3d52426c0811eb1212e03e8f809093121c8134845890e407239cc3f10e7120ee35b8f4c904f02047b248258d6a3b322cfc6b50b3d168635a85a08b3b1ad42ce440587e21012204c3f10811101e1f8840686af0bbc1ab46c78d621b1a361c6b10d851b1635886c489b71adc26d47118d661c42211c3f30845050604081408273020409c413f810204fa09ec081027910761f9841c88430fcc210413b810204ea04fc07f013d028603f80a0813701fc04d441f87e6107a40ec3a11d9d021603e8084811301f404447ef893e3f6a3e8c49b1f1d1f163e887c48f471f443d1479b8fa21e6a3bac7d10ee91f1e42b87ee8ed3215c3b4473b8f8e1cea3cac7c70f291e063e387808ec71f1c3b147b790c21eda008c86100211e3e430878e901f20744074785903a1e12410c845104d1fa642287e8903f219c424481990ce2192408c86710491ef643387bc8fdb20643f64803903221da25ac84f0969041642781048e6f213c39b47e1909e1f823d9c85f0f651cce42f87328fe7217c41d47f190be2042333c84d0ccd1fbe42586668adb20842b647ed903e15b225ac803096911863f884608fd71fbc23047b78fda11823dac7f308c11ece3f58460861b1edc18647b18f6a0c323b4c7b306191cd63d8830c820b1da408240118e6a004239dc73b00211cde39b80108e671ccc0084ef1892601fc778505f80561042794c6bb1e513c7e35d8f1e885f0fec217442787f6109a38ac6bb0e2912fe1fe84be881f0fe420747198d761c62769c6bd1da516c635e85b0885b0fec216442987f610a22b9c3ff0ae510361fc840c882b0fe420a441387f2104a208c3f908213bce24d8ef289c31afc2705015893e40525d1c6b117453b561fc8ed4a0bb130429b505b81864166027849d1df9210631a8557107f20fc40ac84110293e7603e8f9ca0af1f543a250558a3e414e2b38fc0a0a3)) (q (ReplayFast.packedGroup 6 0x12a2992c2ef07521ee2991c21f264315a42cf4fa5893e0a647d251df891612aa888c36104a13f3629183651f9941e601f8ee90fba444404e5027817a0a3c83c80930026005c81380b2a0f30a3c231846920f2477a89cc48322714c7e4198604a63b10e4202531b808602e498ccfdd1f673ecc93853178896133c967531580660834030531388fe11d4306853ca62300e4210530f8dd2180a986d0110a694c2e22a930984be181282ec15120b93fc63748ff0a60f09747d453059eae0212981c02101ba49140ce516780a2459a980c47d081d4bfe2b1855f1cf54bf61e2814ea44b059491252fb80d60d4409852f99eca1d3297bc7090c614bd604292f3890e4aba91dc033091a017c3a3923aa5e3217436252ef8066123490fd21f00bd4bb690584aaa5d700e421a805ea5d31fe42554f739ee60212973c5f720a30fec82852e581da4ada971c15501094b86027849d0851428624d90a0a5bf1d1c3fd84aca5bb1b1440888529f9b3f340a652db8882103296cc439094d4b5e24584a8a5ab11e420a524b8a3e159c925526b892649aa969c48d094d4b460bf906aa59f11e420652cd8b7a10aa965c48102d60252964c3c50e314b1e240816f012d4b16358834101fa1da2961c033242a0182952c0db254a04fa960cc292582300c244809aa583301c0bf8c02a57f05b41cc52bd8256033a95dc107033d4ae684792b78872017a95ac48d01393dee0198f7b01394ace019803918994ac614e82a106553d967738ee9092e3d923fec77d0ff94abe3a787f9095147568ea8850a55b161c80852ab806600fc693410d821a009a954c2f903fe4042953c5a30ca14a963be875301114a8e3568300a48b0f041de8fae90e31b3c92286ef103221c2950c4d120214a7e246809e814300fc24980a0a53b05fc705529b891a12a294ccf77095146c68d884a8a3931a3c8e452979ebe101294ac48709514a4e35e86bb0c994a460198060a51f11d42338097002e094a946c05108554a2e0199238a51311c418e928780aa3e52942c0db25074314895528198ae3bc4679527fa06a01da08ac01500260452212c4e1084a144293ec5e109161eca93dc033215a1d3293cc17109ae156293bc25d0c0d49d627384288a7f00fc21045398a72119c29f51af82a646ba939c15504ba0222087c10f020e01ca938c07300ea088c8cb51b9805246e2937c7090aad40de0b790369f273e4c044526d87d20b92935c03f083d49a62f88252a4cf125491552659ee212aa931c755010d4986234846706c2497e0a6925d8042094a92dc039083d46c67bb84048ecb046c0a980db01ea1d947748ee72361092e009801b0a3e059423b814d0496025a845c02921163f7292cc361029946e624191b88c4b127c7ee461d8c3a11a4312525780b6066a0d5c0fd0356048236dc6db0dba11da92ac3af0e21494e153818f01694946224804921b5493e21984a6a49b0fe423c8476a49712040b58536a4931a3c3625247809e127405952458d9e1c42794c3c30c863ca2921c63d0e3149061d283d6a47f12242528f510aa548f622a923b8ff612a291cc48d0952482c04e52378bd618828f9c07f02fe14648f9809aa46b032404a5233a0221bdc29a523184be021a3f0c7e1108948be3848baaa45b1ba429a522b8a6e14fc28986e924531ecc4188606a1df197487743e382c20f8a913c161244b147c29b522388ea14da90dc65f005a09c42c7921aa4431ba42ae8534a43f481c253521d82d644da90dc097082a14cc31252198a3e053290bc12d024a0caa90ad0ad0e85484e0c481eca4231ae42ea51158c4a187c36d9114a41f163c85f520da15a1fda905c763100148263d987f68f2b1e5441c52078e962002902c03922911f863f087faa4073dc404252018c0a47fe7718086a3fb3dc404351fb9dd21e928fcc3c1033947de24b817b013d1f163e2882ea39f0fec8e751f5803601da8f9c7630fe947c62fb9108a3df001403051dd886a47728f6c0b921bd478e12d91e2a3d7163c2258ed4a3d3112c8f3c5751da9479624190dea3c717843da919c9e0f3c1c10a51df817a477a8f0c3a71e35477e131828f012602cc234801d049d47767808581211d1ed641b87b4a3b7160420451d9807e124c04d51d789be10a28eac7bb06b1474e11591d188a201e282fc44f20bd3ece7d983c11fb9473e24d8fd6a39b09f404f4857888e1274024842b10ae10a28d2c02923493c0e24c8f02a39712040b28090a3930cd436151c78052468a8e0d1c101e9471629d85370d4a1b6c34251c3888a436a8e0c00300bd46fe21890daa37b3ba479291bb82e241aa376c8190dd946e606391b784e2024a8dac5fb025146ce2c585930d0941a605e9068a36300cc22951af806640143a287430ef23ba422951ad899e110420751ab84c6025a8d4c0e9042d469e016847d234b031c8d1c26301254686016847d099e112c207519f892a18ca8cec58122ad466e2d190eca33311fc30f500f847e403a8cbc12f024e0caa8cac451008601cc03a812f024e08fc7fc832b032602ba8c9c5970c6146460ba884ca09b02c482680b2a31f100c4c0518d810a1d34773918b81b645f27fcc29b1ff1462626b841ca09b0f0482651878e8a1d3c0425185851e0952882d1050d09460e2f08632a30305d428c884ca2ff0c440cc517d82ea45ee28c813aa2f3) (q (ReplayFast.packedGroup 6 0x1234756535384ce025a50dd3551cda159c50d4a4d88e6195a524c437200928c632186609437023c5068a3114364d4c7534a3181764d547364a1b811e3a2c11a8a0d1d5a00e42438437143601842e685c50e8616f45268a470fba2924345856924b6161426b88110a1e141c42983510d8a4a8c19a8a30a6ab023c74582351d5a4d547538039086e01843a387fb26af15842565355941a023c9a9d32d0cc14d4611a8fc293e3046c4f8533b864a091a506ca0d26754d3e0478e8b269b08d499e534b811e3a2c7569349a26a4cfe3a787f9264d4cee218808f1d1608d475684ad0ff61d1c0308039088a3a9a995c7fb0e8e046c03252ef811e3a2c12b92e9846a0ae266cd34709551f263e48ead017e02e466c51c78bee195a66cce6d0ac2372c7c2874f0ff24ca23e4c04f093a336c66f92471d9e0f0422384290856137c113832b232e0b161228078811f336404784311d5a0b148e38ea7090e10dc6b880c100f61f2475a8e6d25d2372a8e3cead011e10c466c804f091212742158597141a19747598eb50e1212ac8c9c04f0ffe4cac421845b0c6133660478ead1c1a33646b8865d141a464a8ded33f0139464e21b8ea7091a12ac75a8eb3006610c43fc87ff0fee1d3c4218ee90136027413a91511cda46f48e3817f0e12390c888846f0bbe464c21551c782e2006c810817f1c8546f612b8263010e372a66ccead1c1a123450391bd0ff21d3c0478431058a421c66c51bd811e10c475682c5095646f473690878196421a8decb631d5933760248074940f031c24091c692ef0394008427f88d2094a047ccdd12ee372c13f8ead058a09b404780c902d228044ff820d0b86281a047c26d02de39b40478015005235c48de8481012946f605e8e0d091a00cc8d790051c8646f43a14cdd92ee372c13f8ead02a233740b8826d011e00a46b890391cda120404a80bd1c1a123490ac03320d61d648024a3981924b2a047c08f01924c9c51c8e6c99bb054413692151cda0fa466e521582a2054c7218f250902005404b4cdd819207ac28081f092ef09fc75689771c1a123425487f90fee1fec3a78ee90e8e3e147368cdd1ae2021401981510136017c0b8811707d2159c0f74cdd9f0a39b416280cb010e095c1f482df04ea3bc42248ea692ef3ab44bb80c319b925de75689771cda4d1c254929509163a9c7598299248d25de4bb855d04fe3ab416284ad0ff21fdc3a787f1010a021c0a88257242a05c40ea818905be390c14c851909123acc2ab87091d69485628083e903d525de7568977141a12b43fc87fb0e9e1d1c0429215022e017c01c8ea71d9e06240ab8e42a42b05441f481f492ef3ab44bb8ead1ae2122425287f90ef204ac021921502e2062488f8e42a42b07cc16480aea413482425247c98052010c03a427f9d5a1f24736827f242a02f4706848d095228e605e8e0d0ff61d1c51c52158f923ab46e58cdd891239b49a384a899b34d2c7364b77807605dc04d427f8f9239b413f8ead148a2d8e2b28eb48f9309fc3e48dcb019228345224a2da42a017a3e4c27f1d5a1f244bb8a44941b3ab44bbc55f1d691f2675682dd0186032c7068d71091a00cc25487f90fee1fec3a78ee90e8e021404d805f02a205c408b81ee84ff3ab416282ab19ba33642ae865d1d66122c25687f90fee1fec3a78ee90e8e2834706807f145a0b2c16e93491cda03240658dcb1ae200cc042906125de021c99d809b04fe0a0407e833d262a3cec100820b0f920f4c4bb8b7716c6004435581350b2a390c1b08fc8a69338349a58a39818e4d246b84a2d8aba12b43fd87470fee3ba43fc874f1d66122c5168d71006628e48028e6c947300cc04e8275269a372c043825714714d361318a3987d20b7a516c55d095a1fdc77487f90e9e01e4516812b1cd928b6516803122a128362ae8ead095a1fe43a782c50ace39b49a68a0d1ae2010c516c07500524d2a506c55d1d5a12b43fc874f0ace39b49a6865d145a28e45068a05010a05bc6e54a2d8aba3ab425687f90e9e159c736934d0fee1f7432e8eb309160b2451692471d4e00e4210862f149e4d161dc8718941b3ad475981a5141a4b249a2534d817a4d2e7c28dcaa04f09b48135349806640129a3d14b0ff14d163848a4ea67f1d844218634a673012421542c59d5a0b141218d70a59b0934010814c858b4ce473682d9058a0b6c1158cdb19be4b3470692471d4e121c21b933f09521fec3a3934503d606340c78ed0a68b491c7538437022e019299fc2db058a4b3470692471d4e0b3c0a88849204e372a966d3391cda0b6416d822b006612349668dcb1d6a4cfc0a880850e9a1d443a78ee90e8e1fe404d805d09564d0e0b88117268315740f9533f891a406c01987f70ff63ba43a3809b00ba05c408b81eaa59b0b3c16d822b267e0254047846300264cf42188437259a3a9a99fd33902d239b299ec48d00664cea99ccead04560b6c16282431ae24ce4706848d1d6a159425580330ff61d1c7e152e99f0a1d3c2b292e8a67712a49038060a6734cdc9238ea6a66f10dc42292071dfd4cd64229147a28e1fea999c14f00420932998cf83015d3e8e1f48fa2a65f12040b29028830f03740c38148a65b013c86d4841816202cc0b8827510814cae24e87ff0fee210c3f885570aa605c426b80b7085e09d42cb8636a653122425553278912) (ReplayFast.packedGroup 6 0x4a8429c545da3163952a2dc295016a0edc17254598abe35f2a2bc3e90739515623384750c414136026904ca8a7030c0278ecf031a4132a28c6bd0d7e013c217544f88fe187498986229ea702247a98404a89b122c2438d7a85d30fac12082e8a89709bc8cc5449a3fa12a2880c5f12201511e24584871ced511621c84331aad510e2af8e84a8831af4217543f84de4dda885c47f221550f623f861b08ea14d2a1dc49124b53dde7bb9356a873462c6a55437891250d628c87b2827b14640ba813ca86717c41479110a8630bd417b839aa7e30bec17b814ca1e310cc2544fff88664a5209cc26902713fb60b081891ffe3c925dfc52321e104e69fd857527e204e49fd941305d62efc0b68c698ace43a209cd3fb0e0611fc2ba941327e232047f6813918d13fb69f184c11fd950be042942d8e9e1fe4994c561265149762f8925ca85700840a353fb88fe4fea7f6cc8102b23fb2a14c46708ea188a09cc1750271509e932808482730bcc1778155260a04e2867cf83219d5096264853ca8471afc088832aa4231af490854218ffe1292a0fc7f30fed50760ab813884071254101541b88663ddc94a51f3892e47ca84dc44b2135114e0a98452a72b3d0c9ca5303a606065a125c48104954ae621c92b89f3b14647ce52a582ae4a92944c68b0d89486e18d92888fdb120c90d43f787ee1fb22b6c3f70ad912d61fa84b4a7bb09a49ee4f6181763d8229fc4930a7d40de2409036a4930cd49245253893e494a834c49f20d140b68168406a60300b498042098bf20822951c3472545506677281408ffb1ff425554179eee12a2a0ac269282717c432f937788fe4ddaa08c0cb07d20ba2828c51f20a13dde7bb8406a81f057c23f85670e06147c29d540d8a3e058429d540b83163e6aa04c51f0982159c29b4fed85e60bb47f68084a80f444ca02c1572609500e0b88f9aa8030f4415d53ff876a0aa29fec70327c54fee2f887030c454fc689a82590eaa1e4c9f853f988fe1c0c2f88620a4bb0d8492e8146a7ef3d442ab53f58522444279fcf3f0c994fce2468cd8a7e30bc417682169fdb3fb43a8505d880a417404253ef891a0fc403f82f305e200cc21c84a90e7620029f6c481012d3dfe0168f7e9f230bc41768f90a7d714748d953e980724ada9f3c487086e4c429f2c25b23394f8e28f81670a794f867bb84a49e0b057c78253df84c20d74146824ca7bb17c49edc35d04a14f6613e8f14a7af465c03b4f4b808602fc7a553d5831e403a845c7f925353ece02180290122422c2318fb2a7a74d5c9e8c7fd23154f3e42a87bea2cb45943fb53cd804a093a9e5c4331e1d4f260a4846d01614f1e05d826b25954f167759354a78740240325041806641029e0c47f0a6d4b963a780850ff61d1c01c92e4a77f055c04251998be246629dec04f23854eee3a787f926ad4ee60199150a76f1454431c74110c61bba9dac4771f8b0ff47e2518b82a6462a54ec0f115394ece05e8f9ea2c7054c8b153b1a63e21129d7d0790e853f5e02e8005042914961fc84cd0a4a3f5a8dac57522ad457e8af91509fd30fe423b8fe923694eb62fb865d1e214eae12f93a9810e1d3c3fc8844a74f194432783c50bea3b6a9d2c7470ff621129d1c51f02c2414a9d0c58f262d4e7e23d84310b1e10429cec47b088245a29cdc5f1049d46b623c91aca73312049124f079e0e101a9cbc257049d21d601684cf26011c4624b809a8daf0964044465587561b5c1ac88750e21193e32a846f0c9d4e5638c8f3d07720e62323c6470c9611da9c9c6d30ddd4e4619f86c2a71f04440cf538d80b608ea9c5c3c30e314e26246927ba4f602129c3c6c3270b1bbc40c8852a37b12648de5383a4623d4c8ed538187863bb28c3c033230e01829bfc3451e714df694a8f710111434e869875aa6f700ec01e8768a0f3124c83c53798e8e01729bbc7030c411fae3eb87eaa6eb226c0134f61831205747b080910036118c0585271878249c2087c075021e403a9b9c15903794dae11382a8907f18dc41f85528f931d8c40d47a982fe209c77280a0811f3ab43d48dcb0f92023c9b58e8a8f531ea46b8937180524d828fdc09f23f60aea66cc56119b11f263d48d71091a121c70687c91d4d18961518624a6df00a412b92c6a6db0ae419b82baa6c3099c963534b82ca025a038c0730b9e01c23d4c08f1d163ab43d48ea7237f08d499b47a98f52372c9b0936d1c1a013c8df934aa6db1ea46e58ead011e3a2c246936b9d6a4da62af936789564d963fc93638e9e44d29b0c08f0cc14d7e28f9258a6bb1c043424f9b8a3e059c7cd535b81b604e29a7c23504b20af2977c18920414b7696e8584a39f214c3624a1b809e009a506c1591cd91ea60478e8b1436383401991cf1cda28349a787a8941b4d6c7598a0d1c864bbc13a85f704ce4442977c08f1436473c02b80d3141a390c977816324c202529adc08f1436473c7368e0d00663a2c864875d269f1d1c9a85097a19209f484b51cf94363834756934f1d5a2834721815d011e336c66f84371d4e4d6c24085670a7614dc35284c9239e19829adca0d0a3e390a851d0a31f5d4d5624b92d0941b286c706817f143638349aa8a0d20d54d661338094941b023c7458235141a3ad450d8e0d00661d743af8747102a01847568661091a10dc75390a109ae14642af8554a6ab)))) (q (q (ReplayFast.packedGroup 6 0xd8412a801703fa0512183c04308620fec24e8307263200a47ca430788620a2408787d9106e37646df932d27ca376a144c10f0fae1fec144830715b1507e25585651af92b669949444860f0a2421c810f0fae1fec3ec88370862013c24e8429060e4cb456c93291ab52b6656c93291aa52b669f28ad8860f1274027842b0b2e4cb4a0f4289851251841839461021e1f5c3fd840126523d02a30c289021e1f5c3fd8431093a4c64a3093291b69518624e843105124c64087932d151b1f5c3fd8a8d265236b2546c7d70ff61f6441b932927ca36da087c401021e0c74187831b0ce21a041448d03185232f464c922517da16541238131046a160408d8a8ca44b010c05c80291f2e1dfe0b79028851310c421c843305122fd45ec8bd517ca4cb4a378bfa85131a04338840100860a246108cf3017200a47ca85950b022272144c04307f63e540148c31182a3034996858104b630dca309156821f4894144810f18561dfc9e852298bc248a29e8ceb9086a35fa3bfd1950eae1dfc21a8d59091e52146c08d4b0a3202041f894390efa11842ef914185463f5a84ec35521393f5e240816f04ce45023bfce731aee392411a858104b6046c8c5877f0ef61e4c3a38fd6a3c7006c24081651e4a028c04851959aca10d47484fb3820e03747924e4d89024d2a615cd29086a3742087c431021e309e05c87fd82de3eca3e3c5190ddd17960fe8f8e821f10c491282890ffa3764247810f23b637646df8da504b616042f246ef87e2478a2f2cdbf184e30ac6d9851902ea02041f8815323161314261877f0efa3b9c41b84610f0e182c2f185e50f8e21a43778b5387a2158c0de410f851210c4087480b802e3eba0a2d17500ed043e1b08dbf1b66010c28f81671f3605346ee81910326005401083d1021e403c0548077028a04bc6ed86610e320fb4a3e47fd87e23a446e88eb901723ecc98c8485093e3aec9f285e1106250d4a3147a3a4fa1fda144c43308724894218840107e20a2479394451af2358c244856126521fdc40087f10f1a1d5c6a4808102ea1464a1a85550aae49f42ef84d70e0a35ec3f7849f0546195c6be85b907a2476c0df84c1022e1432184c48102ca147c29e4289a44a0a24183c0b9005210c498c84630126095c24f846f090a3f64122823f0456010c039843307e2049c8cb830706123a4c74a8e5f1c6e1e562f09486861310cc1848e751c9615843fe918a8613010c21983091ff202bc1de825503ee0c2e2c093e50f2a0852184ce771c9a4f449944307805202e48ca4289886648942008f411ba636f499487f70fe21fe47b5856109120a2424f93e51ba90a266de93e51b7a308c60f80991baa0a8c2fb8fb702e2476c2c0946d098a130c22d85e30bca199c3a0881f0aaa155c3d188511016136c382830906160c1c3f7865722da0a2436285b916a545d60979197202645d2912d22528e651dc24e8431009e10ac2d28429265a0feca40948f8eae35fc1f884811ca239ec7628495290e177c23b901109a205bca2f811b02a613bc3308a76a91b1de48c54ff78236462c0a980db1fed522e1e88ec6a9031274218804f0852135c99683f12902398474d85e1092a1d5c71c808102ea146423088150aaa158c74e4fc3842a00147e1548982ea14642aa5481893a10c4027842b0b2e10a499683fb09be52043ab84950bc20fc49f288310fe650d431887091ca9521e04085190fea1e048c55485892a17841f88d4b27ca4a3ea1a88308f231e4400482148eaf099c1b0816324c24a3c3ab8096a903476c73e94811cfa394c0ba825b09025214a3685df08ee099c0b7928f06ba19840cc8b26a90b20c4a41cee723155206260825b1b0208d424081650a3e3b2429e847707a21ba42ef82bd0c0e3dac3d3547f8f7a1cd2a3ec709170d51ee0b294798a3e052aa3bc49d0862013c2158597265a03546ec8dbf1bb6491c2f0947584ea12543199467107951ce912849d08624c646ec8431265a127498c8ddb0bc236fc027842b0b2e12549f2946990621fcc31887091bb950d60409434a44b1274218804f0856165c996843928d2507c9128d691aa61584245932923261c246b5522588721274218804f0856165c99692251ab6361424585612652464c3848d86a8e30d841cc5225a65a013c24e842908562b642cb85e109160fc4a3791db27ca130441888370fe61ffc31884ab0aba150c93e8481010248946a1546fa652519c3fc4ad989ae12740278d5d0912158499487f90ffe1fdc7b587ab0fe251b422d85550aa605c40ba80b71a9e09d412d82bb07a20694133816306c2195456c546d8b02096c302541f81aa34b46958d21248e122c2f08275283d51ae8e28476a8d31274218804f0856165c996931910e2370c6d6856109164ca48c987091b8921c624e9319009e10ac2cb932d10e236d46ef848b0ac24ca48c987091bc121c643885e10916127498c804f0856165c9f28831106e1fcc3ff86310e124ca46dc4871893a4c64027842909ae4cb46db84890ac24ca43fc87ff0fee3dac3d587f123b6160412d86050c16116c34985550aa605c40be8fb704ea0aec1e88870a8cf3dac9f2546582ce052aa31c1651c9105161518faf1f6e05149228198a633010c05c8029263151864199328a63f4c7c994505189024142a0fc633283e4ca2a2fd2a10a6e1c0480852a18a76) (q (ReplayFast.packedGroup 6 0x374c5c9c0bf025601e47679247048a2e4a162c2c5224d043e0878dc129431224a4047eb8fd63c3a087c10f020a48f4a5054a58be63cfaa51c1891f353d5624e8f54a943528402791bf1ba55286244856709521fe43fd87d50e8e4c7426082351e0201946e98117088a127421585110b7e16e459d410f821e48f4695549d86da0de40fa54618bee428a917c55f1a5d3e2e0b681ec972706347fc4aad873a09241cb410f820a159c095810f017e05b40f681f507ce06340c7812b017e1004228807910e219c43408c3d0b2a16042af8b9290e308fc228900f28460c1e35c850e821f04142b3812b186230d405f816d03da07d40c783e71bc2449c2af8ddf0cc21c649174105821e04141838aad1f16398474c887128c13e2e7c5949d1e0e39eaa4fc6e90a7152767c58f07046a046c03287450ef2462c3ab8e509fc705d47f1918aa9370d8c342549786aa04faa37c5e109221eca8f7c5e109221eda783cf0f0b02096c11a87db1e0e1d2c8f7486182e221827c5cf8b0fa63b9ca374f8b9e1e35fa556c307020a03546d98aad1b7e376c6ee866107a21c2451e934514c516a622285a8955b0c1c0828d291b6603540878aad060e37640878f0e955b1f6c3a59005093e00c47c54307820a043c1838489155a5206a4084a8961309d43274ad38b0200e408d92b8955b2b4c5848e631ace525c7499357093a013c74f848b0ff21fdc3ea87f1263a130422284290ac2135ca448e3b273213bc330811b1559525e5698e632656359aa31c1750a32155a584cad31cc6359c5849319a77a3a4a584c48726324b642b28ea095a748f4a4b946315a64b5c74091bf277a39d2569c7fb0e8e3c0473a849d046a018401880650ff21f5498e823501da1114215816f161216f4569549982e2155aa4bd46326ae1fec3a39495823608d403254938b2e10aaa31d463247a356aa47c7d70ff64b5aa31d23d291e361496b87f90ef21d5ca3154918b4e10baa47c2a30bee3f5aa3bc5e10c0d518e8c58d4ca8a3039439953e1806202ca98cc039228d0c1e08280d5021e0c1c98c8f0f0fae1fec9f092d71b854f8678787d70ff63ffc80e8dbca65700e48a39356a63351dc18351c78062401256cc081286d1ff640f882b10491f6641488510d890c1e08280d5021e36d46958dc1046a0c1c6ef932b25ad0c1e6958dc1046a4cdc80e8dd2820b043c08287fd185a341c65f8f0f060e1f623fed371020a309c0878c35290a30920bec49f0d761af415191c6820b043c1f8810502fa36fc74c86251d36178478794630fa505f608787fd15b24c64228817ca63300a405c84632313099c049417d8052010c20093190ce21a040be8f9495b31ff4082810f1e1e1f6441b93e51bb62b649288dd095b304143fe810f1e1e1f6441b93e51bb617dc3e98ee718520fc4247845115b20514a1a8da48ffb04146ec80b91a0611443fe51758f461292816d3e11e1d3fae2c0945096eb160412d902c951b0f442b281be90e33c3c7f5918a82fb16542c08992820b043c08280b908a205f424f85a98cc2292a1e4c48b090e3afa0bec0290172010c98c88951f290416438948f1ba6121c546948f1b6a043c08281191bbe4b5c3fc877923163e6c6d3411980862902082d48f1b6a043c08285611b82377c96b88010f1a05c4202817d01da04640de417d837e04661e88de0820b0a8c087948f080a1304203857510e2374c6e08db5090e010c1f8856126ae1fe43fb877908a20414189831f047e16a47c785d9002e01dc6f083ed0a060f445ba410588a21fc43ee849f008602cc0b88c311b6a0414122806b2026369ca1a85192912177c2ab84d70e0a14342e68652820b114424f8c311b6a462c6d3901322ea1b2c2ec850d0b2e462206cc3c902fa06f407681be80830364020811909b20412a47c871021e51dc6de9485890e43c4a40c7f90faa3c3a25ac515096951f6083832aa8ef043c91e53d788a24f5aa39d4370fed2a363eb87fb21e121c602183fb10e202e40148f9510ad21c60878a8d1862370492884491bbe4b5c3fc87d510e12a360878f0f24a22a3291ecf0f0b02096c3eb923d205951462f0902ca88b04440cc53d19ff23f6a83ec17120f90a263fb9328821f043c1448c271f862fc421a8cee9f8710e42198be8984f1274a284289821e1ae433a866906460ca435e843108020a2461680b90b2a174c240902902ca19840cc90dc860f20dc9f286251a150a2635f86bd0862010c21686750cd210042198c2519ee32ec05c85950b02096c1338a22821f10c408787d9106e0a241838c271a0632f45f6843519d64cb49f28d08984f309c1838289021e1f6c3a587d31dce1f64a22919527a21e4ca3784351f8639caa37cd590eae50e2a22cc27060e0a2408787db0e961f4c3ec8793106e10c41fd804f093a10a4215932d0b4a523c218932d07e2511474d85e128c71254a1a94618eae38e2a22c431265a4f9473e8d811f8708d42c0825b1f853f769f28d80984f0c1c144947718550c1e1448431060e02e46138d030ff9309e18382890052010c08787d9106e309c65e8f9508d64f947ee82a31a11309e2188c27060d42360a9908c860f0a241838dd1185236fc6ec810f0fa63b9c3ec883708620fc424793e51bb62b64a1a8da50bee051256ccc291b66177c0a2918b1b49051624f82a31f6e010c0c98191201e) (ReplayFast.packedGroup 6 0x4bfc83387530f161d5441b825d058a19bca5ac58122ae3b240ac8b528cdf041497f82c520ce1d443eb8581081205c43a9878b0e9a3b9c200815916a651740c9819102fa19bc687900e8cdf0644021817108a201dc03c8017014e3e3c33786cb1a1e404a337c1590982419c3a9878b0e9a1f743aa8793106e0974288850d0aba135c27081b90cde19fc0778595042e17640028ebd0b2e4c2c211548ba2ae3b22152c2a50bc94bfe162810525fe08ac89a82590eaa1eac73d948b05794bfe16281051cf6010c0ac8f850e9a1d4c773878b23163944a5a94d5022e522c73d92ff038153562288077002a059c79254b5858a39ec0828f8502e21d4c3c58159296953262f485170f6552d673d94b525ff4bfc76354c18a3e053aa5ad48b037927d60aa917c8947522c0db42c5820a0fc44fa8431087210cc25182c51ac6359c027849d08564ef42cb8d690912097c65dc5e100fa021c3aa874d0e9e210c93e87f929a90b1625189f5086204140218cbb093a309c21484df058a02fc0958fb100f205c40c78189296a403c12f94c0a96b330480742c5820a27d421884a3058a32ec1f894b524621d3c3fc875510861d34244849d008610ac2cb807d2992538473254c9820a128ca6b94b5a5ca398a65dc2c5094627d42198431020a3a4c74a8cbb197252d42f094c9017e04ac03c858104be08fc122884b1f06537e0a8911ca99310cc72f8f850e9e1fe4a6484aaa633160498442c5a77a128c4fa8433086232ec65c82c5020a27d421984a31cbe4c64a6bc25f266350b4043455b8d461652251c10513ea10cc21c843100fa128c99894d7009e1274215859729be419c3aa874d0e9e210c3fc8f4d091212ac2af94e30abe1fc424e804f0856165c21484d707e2156aa71c275230636222adcfdb02e206242ad854324fa36222adc55b08b614643188d4ea9c3178493e94d5a9aa477a7a6c49d0862013c7a654df886210cc998843929bb1224a6dd1350e9e1fe425594d98abe361aa6bc10513ea10e4218843309464cc46bc90670e9e1fe4244945909554cc605f812b00f208ac99894d3a48e09d478a4f139e26419a998c22b025602fc021933104ba419c3aa874f106e1eac3fc82b904ea02cc0578485093e063c0c684ab0aba091443893e519f14cc611580bf008633cc67b8f15047e091413a9330894704144fa84390862020c25190670eaa1d3c42187f929ae0354a69804f093a10ac92393bd0b2e09d48c193291ab9460e2459182a9af041425190670e9e1fe43aa88430e9a27d4218807d07e2010ca69849d0856165c9b984890956535c9de9442a9af178493e94d58a8618c2a69c1050946419c3a787f913ea10cc9b98489095653462af8e78a6e750b483344a3820a096425152e5a68e4ca2251c4a3020a021c3a787f925ca122c08280870e9e1fe425592ff0ac23a0a9a4c51f0086059c1b08f9b029a404c0c98015048a4f5a972d3291d01128e4fa8433020a096404387550ea61d3c3d5878b0ff24ef424f8e7525ca128c9a483d11d814d2673a8083057609d47db817126e54b9625585651d8127d6082934913ea1ce497254cf89165122972cd6725ca3a7c24584a928921fe43fd874f0faa1d1c0428405080e08340768064a5cb4c6424392e4a99b165c31954cb82b2407aa64c5651d2d531e0b68538a97b0964a2452e589521fe43ea92e50809474e1a1832aa2434cfc04349f593ea474ca5e81050912097c09580bf08a201e4122912102e2063c0c68189298253162b38870a983219463551219e1e1f6c3eb84570ff6022425281512241474ea5e812b017e010c08289f504ba419c3aa874f0f561fe42548485016609d48e982b893eb52f409580bf008627d424e8447085601e42de8a4a93eb0414a5e9125079204ac05f84a90ff21d3c3ea8085080a114407689f4a97b04149a487391cc64bce0ac92f2a6934d240825475a67e419a256c56509594f2617b82f91f5d4bce9dd808498574bcc043410f8ff24a52082c1052952043a5c9cd4b086a4ef4724410f9726043c0828dd9279236fc6ed94bd1b4a06242f08431298230ac0278f551fb6165ca3a54c38ace05840f754c183123d2c00a9020a97b17841f893e5296e20c29e4c10f1726041489293bd18553d869e48f60a96f1254a1a4b93820a52a408781051bb236fc5c994bd0546004ca6094b7015d530600983f1031236940408519296e491c0598dd1093e376ca3794c0a96f02fca5b54c18fa61014a5fc4c10ace05b482754bd9bb617845ba54bb82be11d40a554b986f614ea5c9c10f020a37646df8b93296f3c1c69447eb8bc21faaa5ac48b090e3a52a59c1711d9d4f260098015017606240ae93c8821f041408794a98176099c96554a781763eb400991229e4f04b47fc4b9388a23d2a087c105021e10c421c8433294e12247938c19182a348c5c98dbc9fdb403c09180789e4f10e421994a908623fb479354ada3261c246974fed893a013c21484df184e3fb4a568d2ca9631edc41e54ad8bc21274027842b0b2e52b47ed82750c66210c3ff94afa45e12aaa56c1891a3e4a3e04087c69fdb0fc405f812b1f623fb403c818f201e30dc60393e50bc24a3a793c40108620fc47938dd51e96178400a93e5106250d4a55d2ef1b4552a62188401265a10c47938c2518420b1605f812b0589529e61a8c311a56))) (q (ReplayFast.packedGroup 6 0x12fc00d8428a8a30ddc12954358b4a08229e8c0db292d4f0e06d8732945b00cc516535b8d76193a9a8c1571bd54d063d192d6a62b165c8c153058faa1fec203874726294a2e37480a29ef73dec830875b0e9e1f5404280ed0809467e17a82f70725465613082dea1a305c42c150ad8ace3e8a804c087201245327fac48d28913f760fa810703e12efe5df814e9fa315d42044fb7898246c266ec44919b93ec6945827505c208ac99e4f4b82e242b27a3c5dd0bb615bc2ca4f2783ee0952682c49b0b4e4eb2592c74f0faa4172426c5350c7313447a344b5809e10a2251c5350a7613040a88f52883b1acc35a863086a7147c0b3853a858b09547e48ff4828b178490041158dd2531a082c157296e434207ac235278644d2026c105058a013474c825f022a03d4162804d020a01f41f88087277a3a6c24a8e990bc2013c7aa85970eaa1d3442194b70f6638e42898567031205847ed814b04ea18e42a1854f09690456162804d1d32041412f82c5009a398407a8e99020a05642c093bd22ee3a6a07ac2c5009a3a64082825f01ea0b140268e911d3204141f880870e9a1ce421891951e96010c05f801522463a6c2f082b725de38e207ac2c5009a3a64082825f020a0b140268e9901ea3a6c0438755106e467207ac2c5009a3a64082825f022a0a8c07a4115820a0b140268e610062010c8ca91491ac903d624f8105010602cc06a82c5009a0414228849f01063edc0b88e61197e32f407a845b0bbe21340a28e3881eb0b1402681051d32021c3aa88370b021812026c105083a419c3aa883727ca10740829067058a0454026835309461d543d5825d184e12740278b251a123d5422285ab0852137c26e8d051fb609d407a829f242e0aec1e394c281eb09d46848e5302ae036c14f8ff9242e1b2c07a84c10ace109207ad0670ea21d9c3aa87ab04ba4a5c07a805b057134160b8818910ca394a592d3bd0099160e0b094788947419c3aa884304ba1274027858304ea0a8c2518d80883b041412c8105010e1d5442182c5009a0d4c9de804f083a3d542cb8ec5092a09d431b87091d8d12d61248b24883b3f6c0b8818910ca39421a9c04d022a0b14082808301aa491c13a835320ce1d54421841d094717840278f550b2e467a20ec105058a0454026808301aa0d4c83387550f5609749238275083a39f4a008ec8883b041408a804d0106035480e43539afe39ec08d8ecf02e205647c287530f16128a152c5e117da2fc4a5b8d4b0ace062497780dd02c2006c0f68f27015d013608282a5058a01341a9911f1d750d4e15291dd009a0b1408a82a5020a419c3aa88371fb9028e2b394c6809b0a9420e8105058a097405190670ea21f5c3a387550f26127c0be82a30bee12d400e8031009601347d7824f05ee0d741b683730656485c3658353045601742c091db0cdf03bc10c44b5a1ca19ba051c10520ce1d443eb825d022a476c26085f70546127c1628105096a160c051801d10be093c2b3837b298d12d625a80b49a031464952466f816e05c40c4866e97270e1c0f7466f90ca3922314d45100bd160e05b84b582e206244328d4a883b041408a808301aa448c08282a5058a419c3a88747003a00c420e8739086a4d44739441d820a0b1408a90670e9a3b9c24f80831ab205641518faf0cde1ce47db8355172605c49ad42b7891e50d2152c115058a04146bf90e51d710456162810500860a9405f812b022a127422384291d9e01e426f8171031e062420e825d277a0adc6848c750b0217840ab884a883b394417fc25910c90456152812b017e0b14082807d022a11447a58079002a44947e882ff031e06340c482b71a121f1c63a42ff84ba04ac05f8fb105fe537ca70808885ff11b42c082ff01121d443eb94bf08110bfe0a881570292394a15bc2450256531208ac2a5025602fc0d0804300ae0b14082807d07e234046828d031a0e3ae424784511e9601e400a822b047e091412c8f83224e3ec40578ec508da09d47fc80f9022a135c98280890eaa1d343a887ab0f261f74a6482ff056e39440af8186856f1fc428c94350c520adc2a983c726810bfe3b3848f083a108c0028003042a084c2c1857b08060bfc07a81210ed612d43a0530582a2055c0a48e50854b0b1408282a5260a39ec9de94e2a693455c41c845720cd4c1615282c5020a4c1483387550f5620dc12e93bd26923f6c13a94010b02522a9a4c17120ce1d5441b87530f160974a5a5305854a111c24e8043085616ac082842909be309c1628d03260a04bc7c2874d1dce462c728901327a14c161628d03020a127422380430852137c61391350e9a3b9c9828fdb1ff209148c594d51ca14c160b882c5020a010c12c8d03088e127421585ab184e21949a48e50a5ff055498289f48cdf0d847d742a5858a041497f82a50cde538e8338e7d29c31d5441b93e4a23f4f9441c8457226919be0829135054a0b14082804308a2327464c80830e9a3b9c15185f71dae05140b8911f1c590a9608292ff04ba0b1483387550e9a20dc77382a5023216048ab866ea8bb0f440e0466fa3163e6c72942a5820a4bfc83387530f161d5441b825d058a05c43378117037e0a94a45858125fd0a9683387530f161d347738171022e06fc093812f008651740c98d131a1e403c6898d0f054a404a0dfc56307a206fa337c171020a) (q (ReplayFast.packedGroup 6 0x9bca1941fb83f615b2aa6c22b0bb5415eaa790570182356421a87392a99415e81380c12aa210d401c8f0f20ae4012aa8c5810bc234a412f81591095553e735902729ff03046b7811b00720fcc6e4807d04be0564a82874d0ea251bc3a387670a26017407980d701b639041b094feaa9b409c6d9554b8182347c14795009037206c8c5548987f200ac7ca542f82aa50ba40dd4890f02206aaa4c5650955551e493820f126155160438f7123bd20ce41991569e5b090c7965543a91e3c3a604cc09180e0caa87cc28f21f1204e3bc88130aad54ee24a9486a9cb116c2ab53b58fae102237ed35729ca36e2307c6f70dfa183c9da5195851e465268bcd151a2e0caaa93c5671755493e3a787d5010a101c2028151249d548679c8394a83b036ca0e40c188a203021a9c70306a5030614780c12a414d768cb822b00f11bee37d935ca92f1ae435e86690cea525aa90c0431df602cc237951384c2093aa88d265010d4c1626484bea59b101c202924f8aea1304a27505d890e493a0d8d41503613f9698287f8836306c47f287392a4241747fa8e7b0e720984966505d83623f94a90873904ae417473d92cd88a23e143a68ee71dd205648a8803f1d7249447638ec523161c247288167272a2c2a82ec1b11fca5484a888fe5091a095c39c815102b2055c717905d259a1f4a82ec51f04ae544c3a687f725a61574930905caa27123412b92cd9dd2147c7cd951306c24b32a90d04503613f9639c8fe51c35467e1b0814e9fcb1ce48228df72a763e143a787f9094e213e2b28e2283631ce44278fe5233e356c7c2874f0ff206c46bf519f909e3f94aa180330e72452473d9521091a00cc8a4919f02ae101471780ed280628b27f2c7391bee3e143a787f926ae386a427c84f1fca1ce41f8807d010e4a5c3a687510e8e1f5c2038ff52a4e35faaa1c087252e1d443eb84070e8e1d341f8807d2a4f00cc9489525840a18a27f2c84f0e72448470d484f9fca213aa90d5252235467e01983f100fa1f6c3a5914d25220804070873a9fcb1ce47f2911b2a22549a7f2c16d04ae0fa48cf87391fca341c0ab8c5b1ca13f960b6825707d2467c39c929b0ff21fec3ea8747080a055c076914d17f2353462dc51f02da3f92427c7391a7a386c0b6954307e2159c62d8ded02ae446c42784c1209e4b5ca904c5b82da0fa462d8c5704ae147c7f2c361257e053437d87010042037c7f28252aa87316c62b87f90ff61d3c3ea8747010a10140a880ed0982028c9f492b70ace3854018904f088a10ac2d29478aa67197ca99554184ca1882a9fc26f222b187437f9114989f31346278684aa7b11d429e503d8aea40f2a9dc48b090e38849288e14aa7307f412a55378abe388aa9ac4072a6715d488055318aea3ddaa97c47504a506c696985651b0d069e0d381b1145954b632f944aaa571c0c23f8622aa5317c4a1f55279afe54961069186aa473ba483055219c4234f470d8d05275a083470a85971dfe121c8589310a4df126428c817f24dd547e381944e9613165c584551da4d615248ec551b82ce05341bd93e2aa330f7c81a55178d7a1ae42ed551582e24762788c5f71e21544e0b88275013d5446042950f8e9e422a171c65d05220b8a9afc16726bd543676882e2aa17144c29d51d385ea474aa84c2911f5d3efe1488fbeaa0f405c00e8ed6aa0b056404455038fba1d32a80c3612222093423a802129ff059c0a654ed851e3f6a8ffc48d0ff21fdc3fd874f1dd21d1c042906b0346453252bc705147e1c8c3928a56854b41148ff80c329da491c39c82a529f553f62378254a9f753ec75e84351b0553ee21984391af953e60c4814ea9ef1f7492d54f585ee0be412a54ef8dd20e52a76c28f23fd3f0e14782e4854b41148ff8739054a3f0ca77843520b653b2a77cd8117da2fc487754ed9d7633bc67590ee9f870a9439c904523fe416c21c84331af63f0c5f290ee854b178439c904523fe030c1f8825f29de160430288310fe652dc1018275248e53b421a82a4a9db33bc67594ed1c9153ce67594f1886a2fb2a77c5e1208a47fca778831233953be21c843301860fc43f994b7040609d49238fc317ca3524a76c56707c553ae42187ff25ad53a614782e2a9cf3e8400e829902fa43bc17b8faea9cb157c25254e3892e1eca8ffd1ff0b02097c91887550f26538c115821503ee5382a71d1ff0cba0fa4148826105c153861309016a9bf021c3aa8751106e1f5c945c58123b6182c260928aa9ab341469c54c59b12530e043848d0e9e1fe480d51ff84c247fc12f807d07e24114a618d811a7616042f084990c0a20d441c87d708ae476c04484c102a2159c915815124c2055c6a554c3a3fe411412f80870eaa1d443a788370fae1fe42c091db22ae130469f848d0c1612ac374855d298d525e2ca85d8a3ff1ce412f8439292e16048ff83e922ae38740438a230e9a3ba4302845520c209d416f85c505c9525e39c825f086a10e40438755106e16048ab8ebb04be021c3a887d70e7210c421c8755106e476c26085810bfa10048ab8d091a1605b42b39497209e19b42d281ff0bf24a3421593df049e3b448b382cb0d963d1aa5fc01d002e01ca860c07d0a32430488954b5809210b2a4dc5e107e247caa4bc56702da0fa4a3c945701460e6435684c9293551e637d870120221a1426484dd209e) (ReplayFast.packedGroup 6 0x4003927c900f10e439c400d9dce52dc006917c896b2a3c767402f896a03a40178a9125ca4ca43fc87792316368c7b585e10a3e133c2258167118d12d64038a91005e122c97280c1093a110425a84dd009e10ac61384cf259e15bc267847917860fe42f085910b6634bc80886850e12493436d86e113c65082547c2cb1fb5201e0178a910236201a463c4790a7a2b8c9674807893a110c25a804f0856309c0608806918b477c3ff88010f1a210c0dc907d2305201e26f840115264c5c267855d09de13b42d985b71562477c55c88c5118e2a3c3fb868d24fa0cfc36284b110a6201c2634adf8df614d2549c5a515252b6e29d84e30a792a4601780c115222b6c6944a9195be046c54851c18d561a12548c02f092a2a4256fc02f15b73e143aa88370bc24c5c2ba9308952713741efc3f908f24c5c26785910b6a1094098830f20221a1436d8534805f00bc07483df091603045498a999a4e3e143a787f9283d2a4e9728a930182013c24585e109521ffc4218f550b2e4bdc6974a93891610c42b093290182013c24e842b0b2e52b21efc02f091603a41ef82bf1b8e3e143a787f92a923aaa1efc2bf0916178497283df09521ffc421848b009e3d542cb8a990c610f7e027849d091610c421585970ac24ca454c9192857f10e4aa14295893a111425a84ef152500be2f080e9005e374414a8ea4805f03042f0802f1a5235bc14ac15907bd00be1fd80c1005e013c7ca82bf052a3722565c28f14d30984a8042958b020fc4027849d184e17847aa84450b2e16ac2d284b509be137424a86fb290e36940b3829507ca29a4302825728e129a624a85e128d10afe060802f057d0f7e2c0825f10950afe1ef8f8504be1d343a887531dce1d1c3b3878b02b2046c1fd804f1f2a12746138f55088a169425a84dd23161bec7208167057e470453884c109de14e21efc25f184e013c24e80c10e7210c421585a507f63e5425a84dd0df6137c7c287530f16046c15f828f04c23f6c0cc831107be0d7409883950b023ce454a42bf984e013c24e8431085616941fd8f95096a137c0ac811b0b56059c14a824104c2127421884b5184e0afc534855d09d251e429c42bf95960afc02d81b8857f127421884b5009e05c476780b7057e0b1c5658adb00b606b453484ef15bd48b626e922c852b404c1958295016d1fae24883f30fd54ab62c692aca8e710cc39c53b18bc24ec2a25c25f299d4f7e26b84bea76b11b429e530589824c02074d02701d148b606f9304a2374ed43a850af8e06493a82bd011245903a6074840120ae4f7c85780e9223610cc06095431a5600e42198491200a1d1c3fd95491bc14fae01c84330ff21fdc3fd87d50fba1d1c20393e700c215d42cb822b0ba94f7e85780e90866446caa18db4a237197c219847f220215d4a478406a15f03a4857807d0922532a857c0e9215e446a987c47f06a5446e06084330e7250546ad50af807210cc39c807d07e642bc12b930f051e5404717815701b6021488d874d040e1cca987c65f289615d4a0d50af807201f421983f3252e021c7b7874d0ea21d1c3eb9525080d2b8e2ba930e8dfb45a488690ae81d353fc57180e924564f7caa28257086e12441f993eb1b6a178414795011b3a0204a3986fcaa8b097c12b90d5051e5404717815710914f7e915843727be12449f58db5262e15d48ab88370ffe1bf2a9fc6db0d094fae6088c0d2a7d4f7e21b84912891496628d93eaa45710dc01c955081d353fc0748db3245636cc267847908964c5c8b4840f0aea39ec00b85e11096055c56e8e2ca457097c86a8e7a81d32b8ca7f849101d2046c5484add851e09841b0824c9523112c6148c2d0c4e11e42679317081e16442c48015202237743848563102636940b393e3029a3c947e086fb1e860d7c1bd8377032212fc76884ef1521204e0ba918b0a32204a074d4ff15c64354267847901d2095c12f8d031a0e0a3c22593170b221624a80840f20220054009801727be0934a89836308de1a1405b9445097d03a60ac811b099e01f401c83f301121d543a687510f261d1c3b3900500ba10c407992cf01ae002c06d8575042e03a426792cf0aea11e42c8858922ee340c6838e512022059c9f1814d06f62b72571d4ff2a9e435424883f3018248ac6908d2b0bc22b8c12b94872a952b8e1f9849108f21784267942115c64962a10d3e3290e347a92cc6e928ee34bc41b856528412b8e2678bc3178a11e421892cf081e15d42c88589002a455c80888311dce2b8c8c5815124b2347a571c6272316347c0b393e3029a3d0c697837b0e122b8a915c49101825574267807d08f212441f985e104be556c0a8922b0aba5512aaecd5b1f0a1d3c3fc95491b0d556e12f80892ab31d5441b9557a2ae15d498b554fa9fe03045f88bed2a9e35fca9fc47b0b1e197c8b484cb2a7d45a623d844b22d155560ba8864aa9f0304694844b1ab2097c2f08159099e4b3c2ba884aa9ff5054060954f29fe39ac6d793ab1cd953fe060954f29fe3ab46e59553886e4812a7fd4ff007248146e49551a00a481c96b54ff886e53faaa7cd6f1aaa34947c2874f0ff2477c54fc5651ae92a663848dce95232a64548820b153d415e8139056a36f120c8db5433886a481282bd43320ae553c21a8039282a39ec8a48dd8aa9f0304a0a8d7ea867415ca0a8eac8adb))))) (q (q (q (ReplayFast.packedGroup 6 0x12d61a98c0d04ea3c5411a91350eaa09743d582bb0e9e1fe41558c7f0f4e01345ea8bdf054612d48ef81b32ab530361a982ab18fe1e9c02680a51862306c6358c37146e2f0c606827504b608d415c93370f4a30843f9804f093a110ca499182981b1e9c0528353055631fc0268c1b146e02941a982ab0f4e303406a8bc3248e4bdc6104c6b8f4e310617c82f723e11e9e052835305f20bdc3d382751882300c13e8faf186d310663f83531a2a310c62b825d21261fe43a7808924e605446358c40a12734549948c429a2b1e9c13a8c7f06a60be417b827d195609747d794f50bbe11a423a8087091a1d543a788370ff2181430384ab0dd2157429a84cf0b023382655c2f905ee3ebc68a4c8398ae4a04830925117e91e9e1a982ab0cfa095c64187a7188612348fe84ab0f4e157c65547a7a34e48941a982ab0cfa095c64190930956477c2438c5d189a49a48a587a6a4d30aac33e8257057208d49288bc8a44b4d1c64151a786a60aac33e82571906424c2b28c5ea12712348498087013e1d543a787ab0ff20aec85ac1ad0955424e3ad87611dd21d3c3d587f701120aec0d984aa990702946068c03091a320c04f8ee90fee42d42554fb5893e3b5c7da80b4a0d319242ed4ca584ae313a63fc269189f0be417b926897cb121c80f40a5814a0d4c1559225148d2a26219923c948f099c33e40a584ce0d4c15580a50cf91a0e21c923c814b2ac4187831b06a60aac12380a5063a01346448cdb17be096c11a813102362a22052c3530556471c13380a5008619f618d831905f20bdc12682530bee0aa225ac23517f50f7e11a8be4814b471c17c82f71e2e093405280d286a70d4c1ef84b520d231fc8498ca51806031c34086830ce219f497c8c4f18ae11448d38c490b2a10cc2c08a46994b31fc34086830ce219f484992f9189e4c243fc8ca525294c2663f8c570e9e48c297cd17d25ca300a8e3c3f9005a3e52849cc7f18ae424c6018bc9238e10c421c88751891471e5e482f905f64d5c3fc87fb0faa1d1c7878c4907f200b48e38026a1274be42459092a5f3097c043874f0ff2552462f5093a1be317263fd0931f0a31fc849815525f147fe21981b0834f123421b91ff2a1e129c0d3808498ff424c984932b1f0a3dc4246954918fd4cae17b82fb29814c2618c831d03394bce04e827504da09328f1c16318d5424e8f19093147612049798743261246945e75309947600cc08d9005256e10c443a8c6ca5e728ec2468ee902f64bca97bc43726554bce8ec906b18e245f45e751e3a1260c6418e82f705f6301c28f819d029d45f60148a58a22b1fdc8ef50df85f20bdca8450b58aca30f2849c173091a0be417b8261049a09d404f82899dd20a22834ca9106a532962198f5b1891320e0bd8c0298d70c6418e82f705f606740a34add8b6a143225ac4b506a60f7c56e8c6b1912281c5ea843905f2550c8528ca498fb05bc24091aa98d70fe40168f9506360c748d391ad00a912d61ef84b506a52b7664f8a9185f20bdc13292688cef09d47d744b5981a310c18c82f9063a0bdc17d8261033a27bc042874d1eca318ca97814e87bf0d4c25a83df204e30321efc0c117aa0f7c644843905f21ce433b4a338e9e1f543a590b487bf409c0608bd5181a0f7c0278c91086e27bc97a43df981a03045ea89ef07be212464843df981a03044f780850e9e1fe424e844125c210ac9de8ca507be477a33bd0f9193d0f7e34086830cee0c742ae83de93df05440ab907d18c523163b98bdf086e33323b9c4390ee512d61a98319063a28cc0cc84b5017a41a476788c502ea31f40748c70918b3b3c56e80c1061e0c74098811b13dd12d618c831d0332158424488c502ea0be417b942f152219f418c84b51fb60a6438a8c37187a1c2459a48c58182301c5e7811b02b23dcc2188437087231c4636849d009e10ac267932d22d2165c63e88c518f12b760608bfb01d22f9255cc299093e17ac32d8650952330840748c3705323eba519c35305f22b721a9cc8314662ae41a98bd901722a4255ccc8306a62f640148a5919720c6418e82f7188e06740bd91d90eb61de48c5947b18d5296617c82fb07f6424a1a9c3530aba320c52c8431087232cc43a8c8306a6157452c84371972046c02b8c1501aa3e140ac87530f1606e40b8817b1d9e311a52cca5919662ae49798c1495730fe408d82f905f600b4013803100be1d143a187791dd2462c8a88c6b23c6311a52cc48925b21fe43a787791f0a462c60a8c6b1477059483e4a3780865222519d2e518291f3e024948886a70c6418783ed19060d4c88a8c1514760bdc17a8ab9146e28cc52c86e90da61a541cb839502a2095c86f80890e9e1fe48be87cf103945f633e83190e3e12ac52d84870e2a453e9288cb894b329643818cc714aa19848a587f9095a12ac218848d090e311c9968cb894772ae451d511586a6320c187831d02de120483e902918d62f640988153229d437e1a98c83061e0c745ec8131023627da571d13d00990d4e641856106a605bc83e8c6b02a62b8a83ec51f27e12b8e6418319063a31ac0cc817515892ac60b7870304e650c21a9cc83182a2ac423f8353230231aa55cc565198d2ac606880d5009a2a4e7ad8cb29523010ca448cb3009a120c01490de951f11fc88a49e38b1a442a463c25f028900360aa800c8003) (q (ReplayFast.packedGroup 6 0x2ed61b482c4967708d459d4b85970a2ed4a0f8b86a2cb45949ab555d805a09ac89e8f172ab705ac069428985124542a83c0b920514fd611a8efe9fc305d47f04b858e0a2e125bfc72316fd215e50d88568bcb0a8ca8342b787e60ada0bcc29d0bc901060bc8040a4bb09a492e5025984e4092125c01f04953d6624c8f58828f05a40a349ef82b227ba916c52124593d560278f549a0717dc9fa4c99814a3262420c0e51a0514a624a88408a4b14a4292483f892a20fa8c9c4952325471623a91c4aaa31b8423b4b5196a24e2c5d5521582f648529bcc235226a3b843a8800526f1553e0c480c31d9d552e01691aca047133c811551d9dd21f74a8e5525aa4a0182906c48d0066483496c5545891a05ec516507184ea41c2a7bc437091e14649df933f0e9a1524a7b4fe1a31615840a9811b1fc151be1f9946eaa5f40447dc552388663fd2843c431210d543e11a806093c7161c4f1550d805a3032a84c0bd00993e9e3e8865d1f4e004c83785f52135516e7cf804b05321974a2d950ca1671d1c3eb90b3252153fe21c8feaa9971f440098c0ca43f121c21b921e8f6b17843da9156a75f10d49d752778bc249da7c6c3c71f19473624c91cca983014406e842902223c929fac26127e9514e7278e9728a63b02853c015214d52b61b78252a92738d40bf8dfca8f7190c1e18714a8f3005400d8074a5770f0495d54718bc247caa34c01d002e01d2a29c25d10c9435e86b9134a863097c04754218776094a5c2cbb5170a507e391941e970b1c6c5c2541f8e522ee2a02c3c128452dfe38d872116fd4f266e3803f1b21446e88d8088a17742ec20453a9811e096c6dd539f8aea54aa9acc3e703e94d1e1338f7ea67f5014873532f81724cba984d02700994be62b7842aa50f0134067528184e64b1a886d10d249949d60b79358a4e705a49ac5269886221d291ac17323b1489606081b0a43703f499292f08ffb1ad42b487fca3e3295c52d51a78bda15ca8a5c4f924e9424e151906ca09302cc1e080b0a04b1274a294d1784c648d2388c0330e2134560528cd28fc31f849f34cf381ca4cfc9184cdb809e12742154cab891a4182648c4391785320e06182e498d711146354c798e06531a635c5a70bb5315e6208bc89863330c6208c4697eb10e496b920b2191286e17c82fb07f6286a3d3c16120f90f7e67e92511a3107b62198c2a81cb31fc05280e517ea07b48158c3086a7411405241ed81ca2fd4052904506a6336c0728bf502ba315c246831b06320c3c18e8cc118d632ac04391fd0eaa1d344218ee9013e320c68b82a9095653d42ef854b0c690576060804c81cb12240728c3106a6336c0f6843902ba0544957808483db330402683df18ae1d342468c6b2a45057605282f705ea0fa4130839281cb1e9c66080e5204e315a0a3c2f705ea09b464840e5814a1e9c66080c906a6336c246803301ca1f4c3ed87d71dd21d2c3fd809b256e4b640b881170aba05ac0f640e580661234052835319b610e498e840701ca026c0b8814702fe31e20a3c2f705f605740a340e5806601fc21c83f10eba1d1c95b9291040a039439b47a786a6336c21c82ab009a315c246803318d602743ae87470e8b08d494843df99e630c21a9c3df0e8a1e9c6608c6b091a02641a980a506360c7423c8d1517ea00cc04e875b235a133c2b3874f00aa486c29b91c702a202146184d1587be1d143d38cc118d602641a980a52056296461892810eb61d3c679c0871957095c33e4c6b84ea09f465547a78f4e0d4c8d647a798d61e9a64fc5df29e931ae1ef809906a60fe4052831b063a032c94347a78e8a33cc130874507be12340528f17186200fc17b82f507d20e4c0a880850e9a3ba4635809c8e8b0f7c1a9905f01320fe418d82f9063a0bec0138c0d00a90f7e1a987a70e8a315c1ef905f17910f7e1ef8ab118050f7e9cf83df181b11ec60643df80ae4acc1ef474586a6327c3a243df994a3dbc9d483de993f11ec2c7904887bf0f7c65c474586a60fe417c82fb004e013c0188a37014a2fd46798cc1086e08d403087450e9e44d46188a21817640923d3cc9f06a60fe417c82fb004e013c5488cf301822fd401887a704ae28848138c309443121c21b841f810e1d343a8874f0fba1d1c3fc841f00be129c22584d7022e157481d47a781820d4c5488bf507f20be417d8027009e33cc21b80a501861e9c2258a20993f2a4462b4c0d8b1e110c208435386a6303463f8c56981b00ac05282f705ea12346068c7f17ea31ac830875b0e9e44d404380851982095c0a88c9187d20e4a635c2f905ee09d4655824d04fa09846604c0d805a31fc6184bd584ea4f224f8c2a929e90d4e015835318fe2fd21a9cc7f005a029461883531982416c679843718561e9e17c82f7096b095c147824c86a700b461891350e9e1fe43aa87ab046a09640528845057233cc13a8fdb02e206244328c78814b0c6c187831d06a60aac0528c7f0f4e013425a8c9f19b628dc06a8bf5048e04c411a89f0896b0d4c60691350e9e1fe463584b5108a4ca45ea44b5896a1e9c0528353055631ac06a9247181a44d43aa87ab04ba32441ef82bd07a233f2635c7a7188230341a982ab18fe1e9c0268a37191244d43a787f919c2122caa48ce4896b0d4c60691350eaa1eac12e82ab18fe1e9c0268275096a28dc644940119c9) (ReplayFast.packedGroup 6 0x33ac86b8c50a93f1d547af88370982527c305556f878a044476d867b09c117d63e880130886428423485f5081e104425b904aaadb10e4106933caad70eb407e8f3aaad300cc95c53cf8872101a982d3cf0d8928365068dca9ebf3d7c2044a0394064c1450052b788ca14ea58ccb11256e2c62ab3c6e71f89089e1a38f39044d5596428955eaac70ed416383ecaac30ed416483ecaabf0cfc3625545874e0d62434c869272554f606a815d01a152ce21a8738a83f160474c53bf809a3a2a113c37f283e079c280850306d60e0c1c084f714a24efca5982270bb152ce1a382432965089e1138250a96752cc1f654f780524b1aa59c3b504a1288e2c08a22a77f507c0f393bea83f0e041c192a30a714fa60148f8680cf034403380b6a183125c86053bf868e04c2826c32720994ed623284730c454dee21c9448a697079c1f6435b87520d6a434c86910aa1b0a013c8e5004d29362358a4ca677010c0575305855a27fa968c02104a94b0e241861a94a7118c9da4a17aa12034a508c06b0bb1283e5088a53142e151c5074a538a92152c52952b78e4e2c6a957ce110362366a941c46508e214da930c0e91aad49566db80e91b61474e2d885d894a311a4a9e4a1194b629442a88a10844f0ed435e822723a5488e239802504a9487e1a892fb00d64cea3cec7bd0f3948562189304a3a304ac8e851ed8872046caa2519f807e0a228c1c83325ad44ee2198460823b12341f888130e12047288ec7f921e1446688c9150a22f125c90a51159e7e3bb2861c48104e24d2c78cc01721493c2e12d92e89dcb00a405c80929d4705ec8e64ea1891a1f4c3eb8ee90fba1fec8ec926b0a92129a74ec2911fe51b8637087128447088c1544e9785e20bcc39d4e8f9e320a0a733c49f1e15381e135920e9b8b005400d83b3201e01da6b5c4692445332e79e83c5032e06747fe810b02991bb634791c90dda214a664c5f104a1331e33586790b293316083819895e30c7c188824694e305fc9614a2da3b2482c82e48578172215a316c1550c591e2693e91148c5b3d943a692e28c1f05543c492e288c300fc8b24295852a3a3c7ad84608ae3444c772935488c30a5474784611ad6183c74e862d1b8a4e8c2678e3d01b6055c9df87550e9a210c7738a2d1c0e45ec0b88571086e3a5c9968f5522d23f6c75185971d4209d48c145719996331c14a8e8f1d3a183c2b38461099e4b3c5168e070c5a37149d18e3d02ae12246b58f7329ee3a5c66d92e1093a15bc26e8591202215c2516cd6b0c5a371430782951d1e4e8c71e93bf0e9a3ba424492d08c1f0a547478f5b1d3a399c3168dc51ad6046c0ac860f1f0a1d343a9874f1dd21e2c3fc93570ac24ee421b81b91c0e52cc74b487382e2467a36ac83323bd18b614a91a11d1d183e14a8e8f1eb6118414a8e8f10ea0352230c29508963a3a1d7c039243d0a5674e84611b8a0ebc6b582951c0e10e43078e3d0c5a101426093990aba159c906817b1ccd18b62308dc50c1e38f40b2851f075e35ac14a8e07006610e424684810fa61f6c3eb8ee90e961fec04d9005256e4b4c0b88e67022e15742c181ef06e214ea307c3af1ad60a54703860f263a1f4c77493548c1f0ebc6b58439052a381c06d848d02fe4d54516875b01da430a230c2951c0e1184a038e3c88c3020ca0f83af1ad60a54703816108c213042b3922708fe4a1c74e8439091a41043a7808704ae4982230c083283e05841d78d6b052a381c2b38e9d019e10e4202848d0faa410214ac2951cce013423f84611b8a05ac89d44619d3a0ebc6b582951cce013423f84390ace1184236849f164a3a8c3fc92d688c33a741d78d6b052a399c244804d0872331c66584611c7a4abc9df446188fe159c28f92ef244e008c06f84d1222d0a561d78d6b0342046ca0f8e9d009a0a547f08e3c852b10e42408cc71996147c0b28f7726ae1fe43fd87d50e8e4c749f4806509823a5c10693990a7a12743078294875f1184a0f848100520ebc70391ed00990ebe2308a711c7a399c74e83f11992331408ec173091a036c0a9856123163d94a43881325061df43c386d5075e18b43af81b924aa454408e937b10e529c6230941f005212047338e9d02ca4d2c12b8a7108663a5c2b092511d4644f475091df0ff23dac8ce4a719d3a1184a0f932f1c0e12340b2851f090229c42ae8a9d9f6e14da538ce9d08c2507c9978e07091a00a424081650a3e399c96987f90fee1f54774840509824e6429e916502f600c401f809f1d2e09d42238a7109de10a42378fd694e301dc88e8a7101da2a72538ca7101de2bc288ec3451e891dee095911c88c3118471e902b1b8a3a743bd84331d2e4944751940f1d42407e2c088c68ef7118471e902b1b8a159c98787391d411bc6246807d203d11868158dc502ae11843bb8e0688c304ac74e8cc7017e1184218843300f23a5c9708ecf248e091437844618a323a74244804d01b640ac6e2815700fa0fc4aaf817122f621943bd877d04ae1f5c23084070bbe4e7aaafc0bf1f17159c0958f8aaa7f1384287541f9cce37149728e9c8ae30fe423c924d0a6a15c4a9f500b8042053a56ed19720161b2c93f452380f201d4023919688272b7420942a7854e3b5a290c5230a42412aa02c01d0deb3cf47d746f1844650121eec6f10cc61bd21ecc3a91e5d0c0e1ee830307b1))) (q (ReplayFast.packedGroup 6 0xa9461b802920653056229806919a60a9461440fb80d2029407d47cfa1be01a23b2c03f22bd114e7ad8452896b2a44420445380d2114c17c82f7096a01a402a84530eca029406182f905ee1f3c60a80870e9a0a3c12a85df00fa01c44519436982b2f3c07280a520b64eac638476580aa020c17c82f71522437c147824d1082342412b808718ba32443a6876518ea0be417b828f20b6095467585df056d3026775871088a701a42298bd9a10e01a252cc16d20a5114e02a80a519322fb4628803314b231d4229874d2462435442044539dd23b9c2294a5986320c740ce932a8f9f030c3b2c18920fe0bdc17d94f881f7437c684405581f6015461446778e12204a02ad0270cee471c23e831b063a469402a4677805a45f450d814717da314464c91e318ea46bc90a876481f7029479180fb014a308482d80fb18421f3c5e18c030cee00cc52c92c101f6308477487f723be30dc5e4d1ad1527004c8e14a598abe30f233bc7a7014903ee0528677005a03ec3d38c0681f719dc0168a59180601fc0158bc3086e00e41f9841701b6437c61b92d701f64cdc3fc8201002119de33b8a59818233cc5e1843701ca0be417b90df051e30dc1268257181119de20b831b063a19dc1a98054946f437c61b467787f23e52140c44b149501a633b8a5922fa012451b8cc300d2095c65e828101ca1d5441b91570b0252246594a598cee2a4c51b8cc314b21fe465c849121e232f252cc74f00d2095c0438267182928de33b8bd9146e311c0158bc9182a01a412b82f905ee021c3a68ee91f5e296413a8c5e97b32f2433b806904ae32cc65e828101ca1d443eb93cb229d2f2613380688cef0c6c18782f905ee2f641238cbd01ca17f433b8c31182a3294659804d08723c3c62387d300662f22652d1c700e20c6c17c831d05ee3ebc15180550886169c850930109ce176a618c6770c4e32f45ec806904ae0be417b808305023ebc618874d04ea00cc7a84677997a03945ec806904ae330ca7f8cb3089601a412b8bd9197a039466194ff19660c6c1878247197a039466185e1091601c433b915728ee15d476a85d70502165c3aa874f10861fe431891df0e3a0a5233bc83908ae21d4140c087182901a66278cbd014a0a040348c1502d23dfa034ccc100e20bd412f80870eaa20dc33b8069166f083c5a040699982097c140807106360c3c5128b37048e01a4a444677a2ae19dc661405980b203ca33ec1d501610a0633e8cb280e30a04652807104ae19dc330467d809a19f2652cca500e10a06548884100e2095c6668281014a33e612f8c28999b01c412b82f905ee0934165903684ff09fc8d2428187d233e2038d0dd00e20a0417c90f9108101c686e8071210e0292038cccd21ba0a0403892b301d23174675802d14354ace86e908787d2098467cc2f705ea05b41c94c099812533c8138c3c98130fcc24580a506360c64187831d1e461e9ca678c090a32157c0409174999b437414080c100e2421c66692b3204e33e2959c0c11fd610cca784ccd99d633344628feaa10f4374038828119224162766c49d009e4b842dd842e99f3334c46294cf1835324605e80c318bb00bc64c44b3817a3c5a140c28121ba3174614826321ba12cc1408c5d1852031c01482f905ee09fc0494c5d80e2437454888410bc20be417b82f504c2093416492e889670a0403890dd096631445f68c290932098417c82f7049a09d47668086896712cc86e826321ba0be417b8f1705960932259c28100e2437417c82f70cbe31445f68cd31082126401985e10b0218144188ee925e50a0686e908718ba12cc07280710502455c41c883708ae1ffc04392d71922306a140c4b300e2039486e85810502306a679cf23014912ce03884b321ba0a0607285e11f321ba405282f705ea0a02259c0a521ba3c8c03890dd187a12cc3fc8bbd8abe477a259c0e5014a0bdc17a8f6b28ee1ba4140c3e904c20e5207dc0e506360bac18e8055238e2f0c6018bbd18424ec495988450fc201fc1f99337086e15fc2bc87f9043e08dc102923924763dac8f78011050203eca3b86d109663bda62ec0a5208a4372038d0dd00e231745fd824319e531760388d09014a4374abc8c37010e1d3c3fc884519f2416c62e848d0956157c68c557980e243746849087828e0292679c0711a12029486e8cf3028e30da679c0a5210e33caabbc71b131555d630a871b131155ce21c933c8fe705448bb4001891620c43f98000a9df122c000cee904fa3d64781809f0a9e00029c2c5fd0cc14ba6a778f98a3fb4e148e450dd80e231fc3304f97915a291e39188a68cef310433e40718cba01c433b8c41148d3d4677492b497ff12242af84ab1ea215525e4cee917fd19de6208bc918522fb4628808700661d34774849705f20bdc33b809c97932f2461e8c03178612340198f971dd2435e3fb901a9f2f0be417b8bfe97932f2414a94c3188d2ffe33b92b497930be417b8faf04ea3e5c5e494c317fd40a68fe901a9f2f021c3aa87ab25d1313621c912080e3196432e8c4d0052291c0ae804321ba28dc05c8d151f2e01c40e19028989b197492882f905ee3ebc620827521ae31346108c03007e48e42198f5b18353136626808698bf3bc465c4c4d8e9e1fe462f8cfd189a55c6246901a98bf121c3a6874f1dd21fe477884ab0abe317a86bccbd1852) (q (ReplayFast.packedGroup 6 0x101c2ba8a9584d642fa4f7c4331d4119be0398e2f0dfa389c33782351a86417c7148a951bca126413e89ef1c5600fc71692b5241643c24f7ce2d082e2a546f286fd1c4e19bc11682330dfa389c13e849918c231944f784ab0ffe1fdc3d588431dd20aec95a91cd074a00ec3dc882f1c661c2410186370bce167a54ac0731c5e1bf4713866f046a350c4cb8b211c5919be71686fd1c4e19bc6f2827d05721eac3ff8a948cdf19bc6a180731c5e38b437e8e27132e2c866ce91350e9e1fe454ad1df13df157c7194997890609ac77247ad80664a443ac8f028cdf38b433793371c5519be37e8e271c5a425c6f280570cde367406a94d28cdf1bf471380731c5e120ca868e2908724b5c3fc87ff0faa1eac20382b90aea09d413585f127363324311801706fa44f2039c66f1b3a01cc21887ad10ea38a23d6c7ad1a8601cc21c8e2c8f5b01cc71687ad1c62494471584331eb638a23d6ce2d00e610c43378d9d0dfa389c3d680b91bca00049f2915723ce38a23d6c6fd1c4e38b43378d9d005201cc2fe89971c5210cc9f2804d1c5620e46f28cdd0f5a09f485449978cde15046ce45b78002455a039c6fd1c4e01cc714923d1c5901ce37e8e270b6e38ac0398d43046a4cdc71640739c5a01cc3378d9d08fa3f4c2ba85b71c561bf47138c6118ca121c2a080b9095237943fc87ff0fee00fc7b5878f0f563ba43ee92390c0a4764935853f04f609dc2f181030b3a20bc3dc823304320cbc15e454184ce3c5a039c66f1b3a11f47e98575089e4c042db8e2b07e600b424889ef1bca02e47ec80431c5a17140399157132e13a4418883724fa2e3c3ff8541094927be2db8e2b007e1bf4713827d247238b22dbc66f1b3a110c76a85750b6e350c9288e2d230638c22dbc66f1b3a110c76a930108fa1bf4713823513de38c42db90971bc916de37e8e2719b616dc2d98b3a93df162435483f918ce318c2fa849b202211da337c6fd1c4e27bc6a18087046a1d443a38a951c6219bc78380611dfe38a401887d11c5519be54a8e310dfa389c4f78d43010e1d3c3fc87550f2608d45908e290b023d7c33793789643350c7168431108a38ac86d801323592a5637e8e2713de350c043874f0ff21d347748235010643246f28f1504ea38b406a8845248e38aa4f7c6fd1c4e2a545908e310bc227bc5ba844f1c512c8654a92511c5630ac7164a95886227bc71892511c563d6c71484331c5927be37e8e2713de38a451bd1350eaa20dc8ab857510ed284e2ba934893df1bf488f8e268dfb38b437e8d4313de38a45098d9d244a10cc71592511c6228dc0438755106e50548ce8e2e946f284c6ce825f282a38ba509c6fd1a86031c0148a1304ae12040494a138dfa350c2288e2d0dfa350c8dc8e2f13de38a41218029018e337471584331fd638c477d90a493df1bf47ad8d428f9f4cf491c84a9247608bc11b87f71dd2026c3cfc3ad01fa1e7a37ec6fd1b3a1f3c8d08e288a4f14b429385331fdd1f3e37e8d9d0f9e409c6f247e7893e516a3e7ce2d087200cc91c8e2d0f9e38bc1558c6118ca160424680330872101c95c87d30fb61f5c774874b0ff6026c94892d7075a03f410e833d0f3d1f3e37e8d9d04e238b48138de500661f9c95a827527361f3c00b8f868fcf38b437e8d9d090610e43ad87d52a66101a3e7c5f10dfa367413884831992197c1be86208dfb1f3c717865f0fce1d3c3ea808704ae1bf423f89ef2a6a38a23f3c7f91426021c12b86fd1c5a1f9c96b8e308dfb1f3c7178e2d18ce318c21c86fd1c51284e3fc89ef1c5238b421c81b10ea21f5c20385750f9e38bc32f8c6718c64b5c718849f0bd6466c7d249ef8f9e435471747cfa4621d3c7168a131bca12343ad906104ea201c7148c6718c61d544f788371c56097c98b8fa70f9d284e71688071c52284c7188a2384be55649184a139c5a201c71487e7010e27bc76c8e2a93df1d3c3fc88451c591f9e12f8e2f0bd6196ca1f452589aa14923e7d1b51c611a3693880b08d0301fca71467186821a249c341a5834a490225ac3b91ff9019e03380d489631a34257881e86a70f04a3e42fb8202048217cc6a102270d24180410d82260432091c24319b9011e0b79138808b048c02380451fd9048e0398075047e048a175cbd913dd0b0e0b68a0884ff3ba438840fb81f612d403441fb886a4c420a3c5e109321fd207dc06904c207ec0a3827f18521ce421880fb17da10d467582c30bfa114c34086710b2a33e451142c381f601a40668c91265a342213fc1fb028e32642fe845300d21a04338831905f20c7417b82f504da16542c0827f18ea0bac813824d18a206540b98a13165a0b0c1058b2085d701a413680fb19322fb4187831d0262046c54a427f85ee0bec8f181632a1205342338094828f01a40a38c1483f701a405282a504fe07ec51b427f80d2029415280fb03f60afc5e141fb814a051c03440fb80d20be417b80fb04c609fa07dc4530d0219c40348a910b2a1f3c42080fb0bc20fc431380c100ae01c418d82eb06a601f40d882a5086202945e08c5119f248c424c858104863d7c3aa874d08ae175c41b87b30b2e16c430484b103f6105c34986d1103e1f9c21f435398520d4c03447cf88a6334c07285fd00d2345406580710d0219c417a859514ba28d41078243143903ee034845301f61f3c6848ce101ca) (ReplayFast.packedGroup 6 0x157c7d1d26520cd38f60ab8c6f1c7648c43a787f91c7a055c6378fa32ae2379a7d3c4790056113c7e9840f0b12164426690110df614ea7d1c15d1f4d06368e8818d27a931be0a8815702b201cc7d187031f623d6c134847f1fe63914637936523bd31be63785fd01ca11fc2ae853b21d250a27f9c659246d3ec60ac815700e605447d18fa79eb638d27d1c5fd01ca11fc38184510ace3e9c29d843308da11c47d18c731fb13e8e23f87030a7611b47f78fc29f0f3ba42f087b3000e3c0a5d8d0cf242e4d6216fcbb105be05640ab807302a231d49a88c770ace3fcc38194c70982133c7208fa31c723ec47248f87252e10c47e14fb1886a3ec494b4fa38ace1c0ca6380c304de515c9518fa29fe7159c63b8c751ca23fcc06183e9054a3e8c0f88fdd1c8204b48298f8308da41327f9cc7718ea013482f4bb185be015c0ac815700e6020c0a880990066159c5d88e39019e421c728906704ba1d347748f031ca6423c05186e91f52026c04e817104ea07c41b883871fe5423e83387510fae130426791db1c81421e2b38c7718ea41fe23f906d8e06410429d83ff08da3f625d8c56718ee31d404c83e920da394423f870304de4104a6394570cda2ec2836cc7718ea0a9482fcb851c814106950945f09921bea81fc5f1206f09a49bb5033a02251aa7f7c6bf0d7a109a7f6d25928513f6613485f11e1a3d44a954fb185563e1a7a5d0671dd63c0a5c2d05305d7146c28e904b262d0b7e7d8912104b2055c7d8815102b201cc5c284cf01461c0c89082eb05be097c71d42df8ace0fa47a584cf01461c0c12b82df04be37b27d8cb85086210dc7d84fb788f2146c28e904b081a13547db4fb182b2055c039815120a6159c236851b099e4b3c0a885390b123ec46388c730df53ec626792cf0b1215d423c840f00260544214842b0d7e137c2da945f084a0bac08b8c8384b24de25c2c15902ae01cc0a88b85190610c421c843718da31bc71a8e3f0ace3f0c72190670e9e1fe42448fb109553ede2368475202216947db85729f8711fc38190e9254214ec2d2846d234e3ede00e842a99072e140ac815700e6320c7d38e35091209647ba8fb18abe391a7d3c7030ace531c2608489236133363fc8257249d320e0ac815700e6159c5c280570106055c0ac80731906033c0a88ccd1f4e38d46f3848d20821f54ab684069f4f055c12e8e431bda324498e80ed2475333602b80831906033c043874f199a379c6f486831bd9320e0268e3528ea390a5c2c15902ae01cc0a882ab05d60984a0a8b850dd2320c7d384391c86197472285e104be3e627d3c3e90ace0b7c0d88de91e971234019923b2536045c3fb8f4b03dd0b7e2b383e901863f740f8818f051e0b7c923822b1fb23b42641d41507d2320c7d880c31f85320e21c8e431c8e159c2af825f168d2e16a0a83e928ae4afc7d38c83087210dc6378e3f014613442648b850936169c2f98f3d0c992e16723836306ba1c5417c8b8499070fa47db8c831f6306c47d88de899070a646414fa7a8ae50547d3865d1f6d3f6699b8c729f6f3f6439c8e5709163edc0514fd99c86512c7224fa787d210e421b8c6f1c7e159c05184d121ee2ec695183011ef207ba5d7cbaf17621ca45c0465b8cb648da7d2c315062206727c3c2591c713d4628d846d13c53bfea5680969df70ed412a4e338aea505a621cc431be938b671486209887310c71683f91be2101c3eb87fb07f63ffc6f94c459c5209cc9da4c439c5a0fe46f883fb1be6311462185750b0237dc6fa84871c524ed4139825728923632718c37504a538be30a89849c5b0fe46f883fb1be610cc6fa4e2b88e611948654e298df21bfc7e24e2783fa0a6c9cd4e07846a1eb26f2c16f2a3d36762b1926e9a87110c26692ce99f30884317886e99e70edc0ce4ce181864bbc0c4801b015d337638482030c6e116c2cb855309ae52d2666c48d2081011632e8243019640fc0224cc384ba4d22660c25b046a425a65ec5890b2254ba65cc43721c532969a1805c9923123421c929898cf17c4241847698cb1b4c1ad4c6382fe4d5428c941898bf43149aa4c5da18e4d52623c2591b6a095c62e8df7188e39b462f8d5b1cf6318611a957298bf095c12c94f71b693176155804d1cda311e0b78f7e982b093c12881ff06c604a237ecc45184e3252039cc150dfa4dbc03946fd982a01cc37e8e2704b638bc62391eb1c51311e37e8e2700e6096c7178c150be238b47eb82750dfa389c039825b1c5e17c46a182570872311c6f282a31c624b5c3fc87d5273e101a623c439006642cc3ae92b4986301340694c1580e61bf471382591b392f0624b827d0e1218da5c7d04903312dd6847929096770c4415445af80a616bc215475984d64e6a293c49f0a4d01ce0398e2c8cdf4ebc94840738cde38c40398e2f0dfa389c3ac8d9d226a1d443a38b3b1c562dd421b84331a86417c7144b7580e638bc3378e310eb2367437e8e27226a1d443a38b3b185638aa59dc6fd1c4e532c92891c31c52350c0188235087201823acc0731c5e19bc71886fd1c4e2cec715906d2996494413a8e291a8610e45ba8de500661d143ac92b496eb19bc7188073212638ba59dc0731c5e120c3378e311676381c7144b3b8dfa389c59d8de516ea46fc6a14b7580e6265c7174b3b886601cc71784830cde38c4596c9ef1643)))) (q (q (ReplayFast.packedGroup 6 0x6cc0d283d716660e8c1d08b4f16e6293c08381cb25f62cf410584b48287217439f8b9d04922abc396833b032a185c1ed830307aa20745a78b3303420e7c5b98107028506565ce833b10ba1cfc1248aaf0e5a0aac0ca81a1035a293c599921f167a0ac41058b4f168a029c0e1c08b01a1065692083d716660e7c1d183a10386041c5a78b730287050c0ca80a7149d0926396833b239206d442d885d0e7a1cfc18183d71dbe0e8c1d08121169e2dcc11a8249167a2d141088b9b0b8a2e6231dc48b22e9185e1d183d4896b09245a2440b899e14e21ecc4b5011b2a2c16e8a8106da29bc554808d07ce0f6406783b90d7601c434c864126890236139808d0cc10f6654086bb07720f9c038863b0eda0b741b68385070e102c5378aa911720f6433885cd0b9649fc555861710161982338c1a1029619c43ba878301d62afa3c1c13715a11dd65428671866a1a3c0758671150e1c9c43446718ce20d6c3668eda8ce31efc42a924887b30ee41bf836d070e06841f386bb00e240d41c2814b08a22aac30b86611016189c31e80770b9a171476d86cd07b219c43b5c13715860d6a338ca7f0ce22cc21eccb4b16e22dac5978b6907b208843e2886e8d3345cc05b463b85ba0ee41bf836d070a102c5378aa9268a0234321863d0c4e22e478f86cd0c762b045368ae515ee1a641a0833d15f2173456746998d6a0884826882f0b3a21bc3328af50ed6170457c463b85ba3c7c366863d14de102c1dc88b9070e0e1434c863b158e29d4199876b162e17042e68b13041e2b523b5c3a923aa1b1231dc385070e1a6416e8f1f0d9a18ec3218a8107ce0684537840b077222e41b686bb00e2095442f9539003a005c067832b00ae03e49eb85cd14ce0ccc090876b0eea1eec42e83590d8a0e9c3c14a678d6a0bbc53d8a6b14ce29e41ec83a704420cd4a3f478395da17042e68782811b02347be478395d6083c56646998d321a543478b150b822c7a3b6c2dd07720dfc1c2840b14de2a040f481a105de22e43c18a73158a2bcc54580fd06662ba4541805702421dac3b69243161d2a0e16e836d14de2aa49a28f7d011a217c06747838f06102c541813705ba0ee41b68385070e29bc540814b03d2068445c8ab715a33194561c7c30f0a056e16f815a95573df49a2478386fe0e141c3840b150207a4537836d02962a0c09b81a105be03ac0ad8b670f061eec6324a8385ba0ee41bf8a6f150207a445c8b2b15052aa69a2846508d64002553c0f101da22da540c26715012a9646988d9041e2392540c2dd14de034454086431f6929be9a281d107720b741f68315070a0db45378eda95370b7c54d8dae9547232c550c0eb11d92a6e0a98da094df190c3718a6e88170ee416e840b03a20fb41898a9b0c86029c1544a9b881607441dc82dd07da0c541c2836d1db61b8c9a28a6f8332053438ac0211f5d102e1c2836d06fe102c537871516062d7a545c2dd0c862a0613486608edb1ad4545471594de0e1c1c2836d06fe2a0438a80fd165203ac5614715869e172c2e685c105ba211c0d083b915362ce45b08b5516b60cf402d869102421dac3b688291032209431387150d9a4e143794a9b953603ac5684a9b841e03ac57e4a818b723ec45ae4a6f86da0b741dc88b908162aa41a7884703d22a941bf8a9b15020e1453785491546139c0788aa088170b741dc88b908163b6a545c2212ad522e60f18ef888170db41bf840b066a0d0454d440b870e0e141b682dd07720dfc55581e907da0d2c9218ae715de2a2c54d88b90dc6083c55380f10c26331c550866108163df2577caef01d62ca2577c1a301fa03ac59c8b610d122bbc3ba92f095df0484076805b16ae13cc5aa4ae795de29bc57f8ac315a2087c34782ed0d621b14428820f2ad62bf4573861314612aae1b68385070e0dfc57d86cd15562c143388a6e95571b345ac8a9b15561a3c39391fc96b303ac5b086718e4e19c257dcb5915f603ac5524b0381d62c0a542c0eb1509413607e9324965703ac5954fb181d62bfa7d3c3a3043a0cdc8b74cf58bd619643264cf186f2095207bc07d19ea33c4115825901ee03fc01e81210ed63cec13d90f5013d05e60bc93d69c7b0df412a4c6f8b9a1442183c6bf060d31a62f5847f093e4a4c7e290111ccd2f467a88e66979f147436d853c85cb1234a8842df82a205640ab807305be31bc6a582e51a8a38f45e78d4718f61ba43818d4d1aa24c1c7d84bcf97a22f3c02685f104d231a4a954e3d9a960b946a280831a62033c7d38e3d209a353423f82691aa23fcc2af8d4f272a1c242b38a5aa09b0b946a290670ace1d4429c87d70982476a7d3c48d0e0635347d88d5085cb2f445e78fa70e0635346a882a51a8e097c17294c31a610b9613083e901864654147823d04820b947c185cf0b8a07c429592ce9f4f50546a682a51c7b351c63dc4cf014531be0ac815700e605446398c6f18f516b622385ad267131ee2b38c7718ea41fc7ad8e411c72394463d8e3920ce3942639cbbd18df05640ab904500e52ef60ac815700e631bc71e8bbd009a31cc8338c7b8ea21f5c3aa883704ba4a2a639ce591bda12349b44bbd9c7a31bc0ab8151177a1574638c48926cd2ef66398f5b1c8e419c3a787f918f631c49288bbd1c8931ee2438fb098e7039463d8fa71c8531c671f8c7118e63e9a7e9c4891f63) (q (ReplayFast.packedGroup 6 0x39e42198e7081c7187c310904310590326239846b10bd0316087812101760fec28380e301fe03d470c80c9052a387c06291bf1a81048628380e3021e0fec07f80f51b3602fc69780c91bba375c8df829481ff53ec0628ddd0866375a07ac3fb01c604846eb803f01ea378c07f848d08e2119423584a924721fdc13a87dd1f7a10842cb8f3d1499084e11882391922101c01f848d108a4fbc3f092390fee1ad4412827b1dd220bc83b906a824303fc064829501c6141c0908c6110a904860648295021e03fc283923d018a04849a68d8682430484283810f018a03fc07a80c9052a31846c441218a0e11cc232846b0cb241e43e98b2081ff03d4064829501c6141c087847308d60fec75e8ddd1d9203146c191dd046a3b1c32c866e81eb032414a8e070932032414a80e30a0e043c42a8f811dd21fdc8788d83018a3772064c0e30a0e043c23283fb0192032c0618ddd29f6366c43c84070aea3c3c8b08de081c7141c08783fb01ea026407180cb29f606c2071c0f508e611c4232802508d60a5407180ff02420544042874d1dd23bc47c082751d923ef41bc824e824303fc07a80e3007e124c2388023024245640b8814902fe3952090c0ff1a1e344c087847108ca0ffc01182df0292074c82040ff81fe043c28380f501c61bc409080830132033c21982128667159c820421382a20a542388023177a03c4076814d116e22f41b5837300de22ec45982b3116104862198493236103fe04180f501324af408740e382da038a07bc0ef1185038e1fd808301ea026408780cf0032084c218801f1d7a04ac03b848d19fe33f402b81a108e2008c0718fc50d0e1b2407b8c731e0a061c80740f7915e23b41a086c310b61cf409080fd01fe4562071c3fb010603d404c810f019e3af414a8507091a00641098431003e04ac03b8245226a1d443eb87670e9a3ba43aa87ab04b2015c0d083ef0cd60c0440588af11b203bc19980e323b63d7c30b80f6901711cc232846b1f9a31ca109c3fb1d7a0a5407a82591fe903d6283810f07f6202c14a881d1c3244d412c80bf0eaa1d44a7d8d7d0f261d1c94b823501ea543c00280ef04252076283810f103a02fc405829521ca09640f68d82903b202c14a85071c3e121c40cc4332979202e0418507021e0fe41fd80cb018653ec95745078a0e0a541fd83f91d563ac4087880b1b9e02ec0628e111aea00fc21b93a52a1d202e1fc8507052a0fec7558eb1021e11cc2388465004a006400f846b197244d412c8d750eaa1d3405f87ab1dd2384477891d91f0209d40b88eb71f7a093c6158431025601dc11582e5057a15741e383791e91141e1fd83f91d563ac4087847308d6032406580c31b9e35d470884370a0e3ad4a25825f010e3adc3a6865d20f1141e1fc8ce719ca2062087c3f90a0e339c0878bd9052a202c75a88198cbe29aa405c3f90a0e3ac440588191b9e0fec755810f052a11cc00f846b2896097c0438eb70e9a19747d090791c21141e40e880b021e0a5400c88690362299c8db8d9b0a0e21e42024507821e0a545ec8a670cbe20744058869036200648db84c10a0d29ae239846504de38b2283cc3f08e611c423283ff08d643b42c690070a0d299e087829508ca00648d1810f052a20744058869036237841fd82950362375c6cd93cb10f30fec7508dd690d3043c14a801f08d63bf240ec10f052a007c23583fb1032377440e8efd0361185e2388616903b4114a7d4819821e0a5423280192345043e2328019021e20647d58ddc9033043c40e88691a5e202c40c486988ca00647d5485588ca0fec6eb8d7d02d244fa40ec10f08ca00641fd881d1f56375a40ec81d1016225443c83ef090e00e44529417108a4cdc3f091b10b961fdc40086b50ad21a5c45387dd1d2e4e4492d885110a620a425894c910492076087846507f200647d58dce90170fe41fd880b10d1043e1fc83fb103a21540878869a9f63aac21b8d74821f207442a8895021e22942e78235110d217e9498d1a821f11c423283f907f635d46be8567164a043a42ac81d07f20fec7588ebd21ca360a40ec80b1033114444a480b8032007c85c47c5862a3d8a3c1cee920311dd623c84cf25b51db62f8836104d2402c129473f804a094a338c15f0ce11b1e011869982920de40a7467183124972320c36104d2497a30bc47f0dee42aa283c5670a6912fe3ad87d5081112d626b92e08853004c00a84dd097e11b421443dd8d72141a1edd2d102990f561478ce0873f097413e8f1285430a842fb835d04a90dd61a582d9108d0c0e5ec80fb08a63222124cc471cc506ce4a787291299065607e83a51e7504260d98109155e0e141bf8194836706cc12442c1876a0b041f64249968a2cf45cd85c1041a2e620cacb0b01d62d92084c503172e09245b28227020e04240ca8b90849309245cc85c1173509261078b3d036717345cd41a5972e06562a48b32828706945a2814316ca0e340d28b45173a050c5b2819510a620645bc8b970e5a2e7c344837327262dca0d2cb9d02862d940ca885d0e7e214c40c88510f762de45cb872d067606945cf81b316160dd45b983a11e5d06ce0d9830307ba0acc3008b3d26fe2e620d2c38f161606cc1eb83a106ee2dca0cacb79172e1cb419d86c682872e745cb8b790e5a47245ce8b79172e0924557872d0676217439f81431616) (ReplayFast.packedGroup 6 0x338c38489e48d8f0b4445246c388e2119427e85030a691a664f089df0e522612307c0cd1149141e28389c481eb197c239846501ea55022ccc8a903be2722283c9e10e4e277a07ac3f9055603fc07a423993ca1c8c4ef40ff97b2345207ac0f508e60094132825281eb197c23283fd0dbe20b488040e393ca1c7c4f040c980b62322062c3f901fe03146e785991aea1a6428388491d61031630786990b3203141fd80e30192361c7418239240903262cc80f501fe031423983fb0192197ca7d80d5112a170ca9540c98b3203d4239846507f6187c2ba80c90ea21f5ca7d84068193038c06491350529032623980f508ca18840718699018a0aac07d86c3086606c407480c91c511b0e0718699004a1b1c21a86c28d8f16646c146c3a1f206c2071c60f01ea03fc2398465004a0ff461e8c3f1bc2038c34c859901fe34bc21a860f1bc2031407a865f0cb2378c06a8ddd0922222ca0b820d266d183e30786990b3203141fc86c31ce235d490286990b320fe439e86c38c1e16641fd86c28c1f03fc1fc8dcf0b020fe407f8dcf0d32166469784350c1e03d40128407202e1f5c3fd83f901fe373c34c85991a5e10d46f192d71bb9183e07f860f0d320a542cc8d2f07f247746e7460f852a166407a80ff018a0974307469987f603fc6eb83f91d56166434c8ec10d8753ec39c46998d860a541fd86988d870fec07f8dd704b2031407f82ab0b3203d4307c0d51115166607a80ff018a11cc1fc802507f616646eb8e791d561b0c14a91350e9a3b9c307815d1c32094c1aa83611c9e05cca0e460f87f603fc2cc8dd707f23aac3618295226a1d3c3fc825919fe33f407a847308ca38a431185751ebe13047f98ec31d7a183c8ef46c3818a0fec2cc8e7901fe375c1fc8eab0d863b040ac80f504be16048bb8ec30cba24d2361c3fb0b321a6667e8cff1c5203d47154599818a03fc2cc80a508e211941ff83f907fa1a646dc8caf1ce21bec3618151101618e429e46c380fa2f9234cc59907f203fc3618dcf0866121c88e83f901fe373c61f80c5014a1de43ea840509821a648c58daa8d874b942ccc0f501fe0314239846507f20ff46ee8eb11a2234346898d0f0d860a5412c888b2a7a38a449c8621276a15d47af8693098620b432c85b30d9a3b24499859910c51b0e07f8ddd018a39fc0608e1f22b6395401f849308e2008c0ac887322b1128e1a582c08323009400c801f00464dd207ac0ff01ea03146dc84a302ce36ac6ee81911fc234ba0c8c0ff01ea1b0c6cd84a307160ffc1fe8c3f187a1bec0c8815d0d8e20b47e286390d921aba363c4a307160fec07f80f51bae06446ee84330d86366c062815d08a225541ff83fd187e30f437d899d070a25e42fe848702ce36ac1bc8db908e611c436686e70e0a1bb44cd86c70a5a13f44c881b511791b1e07f80c51b7211c423285350aba204a361c3fb01fe03d46eb81911bba10cc06284611b71128e1ff83fd01fe03d461f8c3d0df611c4232853b0a7a0fec6eb80c51b7206442518dab09e63774219815311b9128e1ff83fd01fe03d461f8c3d0df611c4232853d08e611ac42a40f588e2119401180f509461304a8d469988ca0ffc1fe86fb27c503d607a86c704ae1cfc0c844a38322095c04387510fae101425183fb0d8653ea07ac69901e91b1e36383ff07f633f467f80f504ae021c3a68ee708e61194235881d2316393c42acfcd0c71207607a86c709820fec25182570322021c3a8876702ce393c8b1811b1afa1b0e06086c28d8f0ffc1fe83fb19fa33fc37d80f504ae021c3a68ee708ca4f8c8c58e4e8c1f0fec67f8cfd08e211941ff83fd0aba2b7a251c19104ae11c423283ff07fa0fec3638cfd19fe386475e848d0df6183c7ba855d0945183e1fd819101fe031400c801f086253ec307807504c20342307c0f507f61b1c75e819129f6031407f8431103a056408b8e1900d622040b38e4f0ac205cc307481d8032007c8b846c781ea095c0c880870e9a3ba4363915b23b205c430b873f83da3952363c2570322021c3a787f91ffe387a30bc4710d8d03d612b80c50c2e03d473f4617818a0fec73c81910c2e1b0e134804c8c2f09bc0608e832966357a0c8c50707f206443618e108323141c1fc80ff1b9e0fec75582570c2e095c283843110aa1d3c3fc819107f2339c1fd8eab19ca3ac424384371aea1cfc40e84ab07f2339c672846507fe1574820481d88e60094678473f8032007c23580a70d1906460c8850707f2031473883fb1d56095c1ff801f08d61cfc1c2881d1c2202dc769863f10aa1d3c3fc8eb1090e23fc85a898490ab0fe407f80891b9d207628386c28e7f064428380c507f239c423883ff003e11ac01183fb0292234472381731c2202dc769863f11d51cf66ba84371d6119be3d8859c83230fe433785070d8638440c88e4701fe373c0628e710d33095caaa419188e2008c34c83f90a0e0fec75583fd032213840b388e708322382361c3fb07f23aac01f849301fe373c0628e7108e2008c8ad915910e6391a337c3f90a0e03fc6e783fb1d56095c30bd37d1d61141e1fc80ff1b9e03140ac8e7087df00fc88c4225844a16c207ac0ff018a36e407a8ff518850dce078897a84733b0421a8d868463463c4bd412188e61cfa087c4650032024c1c2809081ff119400c816f26a503d606283f907f6))) (q (ReplayFast.packedGroup 6 0x942e085cd06fe09543308ab70546033c4434ab78192198415180cf150b2afc44e48d5819224bc2e585cd150a11c41fc8019003e008c1f48ad1120e24ac44581dd03a2078c46a8149116601dc02d82df1a4924be0648ab7150a0fa4568892f03d2222a568c3f911cd24be1f080c5126e24bc390872712763bb449c4acf88e64f32542c46500322a1255bc2d3019203141bf83850cc22b3c0f481e7156d2b3e1b6838708e600945618acd8c860952563c3f915362202545c3f914e7159c54d48e7a8624ea233ec2d308e60094164824e86e3558c1274239818a11cc012824f04a6558c3218371069e2b0a07ac37104a5032606480f507fa29cc0388659047219f447383b5055209a45638327159a4ed233ec239151629cc03880c901ea03141ff83fd158e0db41d993b50b1a3ccc561867d07da0c5c566c36310592b1e2398025158b09a41294ac395862b144e5871b13912b16390872713d52b0e4f389e90e3a271a33ec01f08d607a433e4ac186d6094a11cca73019208e430a861107061612545ca7300e21ae47148a8a957f083c4474a8b951629ca55bc88f10fa2abe075888094e711cc2328a7304d21882555c95d11922aa607588ea94eb2a6c4754a7394e629d2542c09703ba024a53ac0c9070608e449a820b12b929ce1c380c890d3257446480ef1351032613480c904720314494898508e600941298869041a2602434c3ff07fa1704308858d130e2624799957690a71a64361c3c30c861c6231fc3ff07f618fc7694585aa8e082c106895a856725e443485c70d31032611c822b01ea03141e38853056603242c288d107f23a241fc83fb1d0e10dc36148d190d21a642e3899890d3170c2e0873c8d8723446b04585818a214c07a82b3276a095c23984650c360fe432c8e8d1d120fe41fd8e87092232dc6598c45205236ea064c3f901ea0acc65b83fb1d0e32cc42980c508e6119472e80c9276a186c62282570cb236ec7468e8909221594a8840c9818a0fe407a82b3196e0fec7438cb310a608e41e3822b07fa20b406485c30b823a2439e84371ac20d8c54240c981ea0fe41598853078e08e411580c50032007c34c85c70b0a01dc6b080c9133116160628853078e1b0c34c42b390a60f1c11c822b01ea03141ff83f900320ff400f83d1056616145398a7510d2163479982351aaa2a1434c89e10b8e1cac03b850313892a162c68019003e170c3098077072a0d1e1a3830090d30fe4644886894eb0f441fc8c8901c629d454385c110d1161611c82b310a617f40628a8501c629d454385cb0b7217042c28811902227ac39289c890231cac38f89ca8b0b20440e98584902322a438f88ac8b0b0f2c1e8833704560fe400c801f0b0a22a44f5899d13b6240c0f286b3043e233403b805b01fa2f74894458587960cdc11583f90032007c38f88ad133e27744ea890503ca1ad410f86910ad2233c03b858500b603f44088bdd0e692a1611c8853078e08ac062847308e211941ff83f900320ff400f8023150a186c34c89e1114a16342e3872b1e6626644e2896f03be074c0f288eb029223fc4648077026e016c6a34a8590a608e432c8a851517170413493b4950b031415883c715074e2c0d94a7f8e561cb44f3493f927e279c39689c894eb1c8c53f893a93b311cc012838d28a1214e11c80f5018a0fe442989d914e638a465983d1191129ce65b83d11919276611588d090a70fe44298e29196e08d45f048d18032007c79a486b8cb23d0a429ccb3046a2f7a11cc8d104721ae463f8e2884732344473938104710c1627989a8847308e418288d111ce17f406283ff07f6214c03886591da621ac48f89d90b9e266c71483f907f61afc6678419136d21ae19d872313aa2774345856925b9214e23984650c3e29fc4ef4239860a2344062861104722344411c6190b1a11cc1ff802507fa20867998252860b23444738821018a11cc23283fd121e29cc43583050d763ca436c861f189e20b2182c9870bfa262c4c287210c22173c2de897f130225e44c1868b0ad2161441188111052214c34586c5060a0d0499088bb083213bc4be4a73904238bc468c8e7104203144688a7314ea1a6432c8a8527162a0a542c0c511a229d45398a8514fe2a1e4f4871f13cd2a1647388d1018a208453a8a850d3123464738821018a243c468891d150b19649c54a83930e262caba898494ff1ca439189eb0c2a279253dc0c50e521c7c96489e894f303144c489870e364b244c54a7588e611942e685c90c3520864108a6f04d229ce23984650c4217149da4a6f88e60094536c371121b0e1c129486b88e611942e685c90c3d2086410891d0c2a18444838919070608444854821818a248448e86591042247c38d93451245208648e89210bfa11cc23285b90b82246c31189190ad21a442c2882110d60db448686d30de5299e48e834b130929360ef88a6927f1ca439589c69267232c39488ba91cf11cc0128269049d23861d9825491a3248438f892290f307a445248738d761b647e2486988e6119471482690c45217e239846b06ea0d2cab0865690b70dd40ee839a90ab266c4ce871b133d06ce0d9893e903b202c490473f8e7e276a3c1d29b0f061fda405c90f0e52247a39fc9d90e52260a39ec97913361ca44ce46ed93ca277c391898481eb197c062847307f211ac07a86bb2526) (q (ReplayFast.packedGroup 6 0x22ec27e897a90b320444c589890e3a25fa2ccc785019201d406288590b32201246ac9271309166603889270b31216655f80c88f0b1e14064869b101721cc3e1c3191dd91e16111815101921abe23884650a7613d429e460193c21cac4e2443b85f20322167c6a710e5056e42c90028193088c0a88075018a11cc01282cf0d3210ec4c389890e361c9c4c5897f06ee0324372947b049e099c54540c98446054403a843b018a0b3c4c489870e4e25fc38d898b06ee03241fc8699011e1bac239802502b623d45668a7882b725940a8847108ca04dc1ad87c30a7a1e140ad81a309ee22ea21dc22302a2119400c93530446054406282cf127e0dcc1bb8a8a871b11cc0128acc86ef11c4011843a86e72a1c394872313d50b3e1118151018a11c41fc8023059e0dcc17a86a706ee0534439860110b229cc0a8846500320e32300c22302a2119400c8601071b0e3404b460180ea031417a86a710e6262c390897f0046088c0a8847106ee053454544c783ca224a1bcc6bb0db201c47e2437380ea0de44a980c500ea088c2cc84c713161c844bf852b06e516660388984898f1b6435d8fc50d4a0dca1bcc0c507fe1cb439183790a5621644e286bb0db201c431c443b9e7a05321bcc22308e205441ff83f907fa008c38083470d763bbc79986fb029201c463688ff026e25ba1a3c9af01e2258a167c22300ea03144c383790a5626ac16780c5044601d44c383790a5626ac1a380ed11950d1e3538346878711cc012838d04a50de642c89c70d761b6453a80711f8a1a9435389ab059f03c44af422384462354239802515d9088e1bc88d500ea032406283ff07f20ff41e18575098e260c34c893f011e14b435782cf13ce257c54386011e6624dc21d8ae90446083c405422388e6009411142cf898e0f0c2ba898311aa03141bc893f0a5a1abc03a83ff07fa1ca439189eb1e6616641ca4223859e088c12a4983898e0de446a80c50a5e260c53fc9c514eb1cb44ef4983818a0de426388d50a5e216435d892987fe0ff4563485990b2272c39189c690b31cb439289e8898f2164263492793ca1c944e248598d7223541ff83f907fa05b453a48058d722ada263c3c3098e2584572820f1241131e1e18379018a1cac263880510b2083c4ac485981920fe404783c30c02235410789270876223a402c20f12b9131e1bc80c50e562354263895d138a14b44d487e981de140c46444c787861a441bc80c50e56235406483f9011e1bac2e6890b122e0bb429684ed1226245435b84af098e20142bc874087870de446a8075019203143f483c310b22b444e9895b0e5626f4296850301ef03dc4d248598d3220742e289d30e5227423f4c3ff07f214bc3f4855b137a1cb44e847e987fe0ff435c8ad1158e273a1e1c37911aa032406283c313a61cac4e789bd113a10ec2c243c391aa01d406480c508e211941ff83f90b2a2b4435486990a6a0f0c4af820b126e229c21dc1df14fd0f0e06280c906f22b4446a872912c21664105893886f301d406480c507fe0fe41bc85750b2a2b4435186ab0566261c4c4869912a61c6c393808f0b8a16cc924898b121e260c42888590416087c57988290fd2168436a843a86f3235403a80c507fe0ff44c08aef00e20de44c4852f12fe0f0c48785cd130e1c844c586bb0df50f0e03a898106f2262406483f915de023c46a839115ee16121bcc0c907f22bbc04788d500ea0314300892915f2261c38d898b06f22bd4487437991aa03242398025059e05b41bc8a7f04aa2ba4111c3c30c86088a57cc07501922bbc46a8af50b9a243a57ac3f915ea023a57bc38f07162624300892895eb180410789290716254a579c43100ea03241fc83fd07f6165c20c85d912fa331c38b4aef80ea2612576c38b1c612bae1ff83f9041608344b089d30d561652574c01f08d602c40598643259129fe239802514fd166606280750d32032423980250b3222a453fc08b05aa034433083792211166653f859895cf0b544544ad187fe0fe45684ae58b9a278256ac5c113c12b4634e859491ab01d446d80c507fe0ff446a8ad111da1c8c47888eb0d762b1a568c07511b623541ff83fd0d7223ac563c0710df52afe35c83ff07f20ff42b38a759a2a1bea46ac0c508e2119429d88ef0a7a1ca427a88ec90f3277c4f2871b13c11b1e39089de81eb11c495b40758d8e01d446a80f503ba229207ac473004a03d443c48d58d8e01d41c2838710f311c423288790a751b1e23980250d8e093c03a88d5058e2292363c8d500ea1b1a518c2d106e12386232801901220b4404b48d580ea23541c2837f06da23841f6834d1555238623980251df5235600c802500ea11cc2328eff08e60fe4012825306de0d8453a407588e61194012801900ea3bfc133807591aa01d41fc80c508e2008c470838506da0e1c0a68a9b11de23b438d88f107b22b1a470c07511c2558418b80c911aa19f403880c515a224dc55b89390e3628c449d4ab787fe0ff437d48e180ea19f400f846b11c202cc05b83b707da0c5c189834b00e2006400f93d701a924be1b6825491c301d433e847100462b3c1c2836d029a034456348d580ea11cc012834f2ac22354169824e91ab01d41a7956108e6009447083ec80eb24bc2e585cd00ea2adc13388d480eb006400f807503c601da55bc8d5019224bc169836d08e6) (ReplayFast.packedGroup 6 0x20bc38687b8850701c40ca8705036a13d44ab820f0b9a244a11dc99109ea26320e1c071032a1c1403a84030b9a24440da820f12a906d635c847308e21a840d7cfc506d61b9a0cac705004e01d4062885909ea26144bd85c109fe2604071c40312f1009e03a80c5078e009c382871f10b20dcc07184ff09ea170407ec99d012326b420189d2804f009c4f580c501220f1c4f3833b01fa274c34581950fb2044a0cac02713d60314048893f078e279c19d80fd13a606bc39e84eb13721a2c35892c9077e240c4b983a505de040c3d780c50d3206542e7881c835f279c03a80c5080626b4944885110ba20a408992c912060efc4b981af09c626e20d7c6b102061e1499241138d32189c321863d03661cfc110886e81fb03f406283c70122009c42989ea81fb03141e38091004e27ac34c85b30e7e279c19d80fd022620740ca873d00ea06cc15881b51272070c11d82830c4e06ba141c79b10ba1e5c414859d0cca1b120e1c3fb087210d445482d51d2106d6158833b07f606d411d8439086a2bac32f8e90836b0cec3cb879b0f76217436283ff07fa198c3438edd1e6625ca0d7c61315ce19820cac699043e087439f863f0365044e06285c50d3103f604880c5078e170c34c4091804e2b540138075018a274c04880fd0c01024601389d300ea02444e480fd89fe267420184f51359024601389eb0b72276c4e9807507fe0ff42e685cb1242267420189ad09fa1a7c4668f33036a25cc10f86b507420bbc27e88cd0672016c27389b902023bd417d40678d3e044a013c0c50e560244033802701fa2044300947b0b8219ac4de85cd122e083c089895881fb009c048806700ea13d407e819509fe1b0c0d4419581fa01d406481c281fb03141e383ff07fa172434e85b50a06170407189a9123a23244eb84ed1e660cdc35a821f136a25bc257810105de0e84186880f09b6106446840278122019c0628075004e03f427a81af032a038c27f85c10351065603a847308d613b479e92c90d5e1b3428184ff032a16d42e08650832b189c0ca8999122226344c9898f12ce18f434984af05de076e3fe8994832b032431e81db0806251c48c89cd118626cc0ca896c83b7250c48989a7117e26844b4819585621ad402d8101032906be27f85cd035e26620d4c99f13aa100c4d740fd818a1cac1fd88110c022514ab789b10b9a03143008917066e087415885b90b82172c4df89bd132210ec20c84fd26422304417879b2719009e0488067018a1cac0138601128a23ec2e6891705620314300881107fe0ff42dc85cb137e264435a843b09fa1a7c4608f3301fa016c4b5819585de3e9a013c09100ce06542e6809100ce13d40ca80270b8213fc03a85b9035226944a388fd132624644e684ed055e0cdc10e89b3020612bc20c84db0a0620344618799271906a60ed84030351076e106891083530834489419580ce03141ff83fd01c6252c47f84f509da0e8c4d489b50d6e076c4e785c90d3a24742818f33066e087415888c912de06a417781951e6d076e03a8403038713fc4cc40278122019c03a80250032007c01184ff038623742e08027080613d446f41c38122019c27f801f08d602dc0ed81c30b9a0a0a0e1c92b03862252141c4f500ea0a0c44b84030b822272141c4ff00ea0a0c16a85c109ea24c4201892c8507006400f859901a5086e47e840311ed076e0ef888d03be2214048806709fe076c0ef81a1112a21f407e85cd110e016c10e82b10ee107264ca85bd1221019e0628729078e007c23588ed0d3224fc1b981c900ce25c4372947b016e086c49b8a4d114e070e16a81c2843711cc012939680cf072406283c70e5211cc01283550da60a1c4998067065e257c0bbc38b04a5019e0628285078e0dcc18f938b050a24fc0ed82ef12020e941e3869907fe11ac1fd81b3114e019c49b82af2a8a1efc3e087bd0f421f2c1e98177043608842d8873e82ef1da40bb8282850b24fc0ed8901074a0dcc1e3869908d6189c31e86430e7e06cc11088a700ce24dc15795450f3a0a12033c2d50116019a143c2ef078e03143948373063e072448083a50d320ce407e82870ed21e1431e86430e7e08840d94785843603141ff83fb0b621cfc1108a82863f031434c83ff07f61ad439f863d0b620c7c38c4287818a1ca40e48901074a1efc79741c9818a0dcc49f83c70d321ca41fd83c5039229ec79e956f2486189c3218971136e1cfc5d181b3169a0bbc36982210f0a03141e38699127e0dcc1e292430e7e08840e78107026606747b3809915d21f0497d87a1103a0ac4143478591960ce408087690f7e3cc20e7c3c5039e3312357c3c51db516662818076887701d40628601134617041a3c403137906be03a85c90b9a03264e78403135102460a880c90d5e0544062872906e60ddc16f8151018a24fc1b98377078e1a6403a847108ca0ffc1fc801907fa0fec29e86ad1e6625c42b384f709e6232c39e81af00e63d0409b809112024b240cb86592a1103260a880c50e560d1c06482230a06256407889a2868f1ca41e3893f12be03ac078893309ee26aa111caa712ae03ac45f40c989ea03d203ac0c500ea088c06487850876166442c898309ea0d1a4c1c0c50b32260c111843b0e3e25844e380eb1199271e06480c50f0a166403a850310b1260e11180c9087601d44a980eb01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c35c82ab01f629ac5688108839f0534033834f108e03d427a807508e2119400f846b2ac6033416880b725924e9c2da853d070206ce0d981cf080624ac48881e1841625520eac019003e16620e7c9191262082c4ad41b3922624b41058956835f13d403a85c905ae042644e88950806225a07ac067069e053407b810913ca211c07a82d7114903d603381af01ee04244f281b312ba03d41c28935041624720d9c3fd07fe1a7c7998473004a0dfc12941af88e2119429a4113868e268a084c067029a03dc08981af0366042428284f9119e03bc4d741b3869e211c16e85cb112906be033834f0366172c0d7411380ce0d3c2188113036606be2e080710d72019c07b807508e611c40d489630d3e06ba0d9c067029a558423980252a26211a089c067069e05342e080f70b9a044c10789d5108e082c16989308227248c42380f985ba221a071c21d043e2522033c02700ce254c07189850b8226042e6820f121d038e013806712a603144c3872712fe03e44be84ef09c6038a07cc0c5004e03dc4c5806712a61a5434c8987066a1c9c4bf8f3d12ca1b4c08980f914f2073c321813303660e9c9828f6681f3044c0138987018a019c4a986950d320cd4393897f01f21cf403a88f509ee25ec20189810b661cfc20c883b10121b12089c0c5004e019c4a989870e4e25fc07c88bb2262044c4bd417782fe01ca089c9530a5a03ac46d40f98a0213cc071c8bb01de25ea033c02707fa0ffc07b898b02263ccc4b282ef029a019c4c38689018a1c9c4bf80e30d760bd47e286cd06ee1ac434c807502ee23d453c83c5039e065c31386430c7a066445d809903661cfc07c8341074e08843dc8f1b10da0aac37985fd009905de1fe83ff01ee009c4c581131e66019c4c38689018a1c9c4bf80e311b611c42328171063e068c45d84f70a79044e0138067130e1a24062872712fe038c46d80750d5a1aac4bd898108061cf428081e081c7009c06280f7131614b44bd80e30e7a05dc33586ab1302009c4c380c50d3203dc4c585cf103a0cfc36288511052044c3894177930e1cf4275897d0d621a6417a86bb07fe0ff47e28f330d9a259417782b30b9e16ec4c0881d0e7e15a419f84b1239d038e013852d12f6009c07b898b00ea11cc1ff802507fa100c4c086ab1e6605da033c027130a01d42e085cb00ce038c4c0414d88e211940a6830c81c7038c4bd414d804e075419781d5004e053427a84c711b625ec0f0c0ed117507560a681d503c213d40f382f9066f0cdc45b88d901da255a19bc22311be03bc45743318a9226ea0eac19103a90c360b6853a83ab11cc2388465004a094c1b7853a83230e1407a414d818a0c341988337029a1c9c07b81d503210cde16e81e90a0d0cc618680c5004e1a64198865d14f10cc6013814d018a1c9c4bf833101ee009c79e898a861b03dc013830d13163cf4062814d0e4e009c186897f066e074c4494337804e0c34062814d0e4e25fc198c1a1063e0cbe0ef8892863f008c238814f004e23d44b286d30ed6236a186c0c5029a1c9c07b80250032007c01181d903aa2b0c28393750772074445c88fb11820a1c4b582ef075231943df92c5268a490c32189bf044225120eac0c50e4e07640ea81e903ce229444288ad10fa0c341438890861b0ee445282ef0da60ea41ad87bf258a4d149218643113e088444641d983b207840f4888083b3009400c801f0046238c0ee9374829b009c2398025130e05341bf8ac0829b009c4c3895f061a07640a688ca83b3009c4c3847108ca076429d428788e60094372836d032b51ec127414d914e077455040f7804e031438280f7158621e40ca871b130e0a1c0a6830d83d2229a0a6c0c50e360abc0a683b312be0fb41b7834d15450536062871b12be1b3c359847308e20094011897107560abc090838511da0534186891f0696558412a430d85da0cc418f894d043a0c341f683b712020d6c09b87bf00e61da40d180f10206232c4d584e9136d0c7eab0830d869a03ac465428781ee009c06281950e36261c3828879158611cc0128343050e55841b58254855f0b744534287818a1c6c2388023034207540f08901029223b4143836b12e10a1e367876a850703b44774195804e26240ca8381050611c4232853c850703dc0138989018a1c1443c828305ba22a2141c705018a03dc43c8071004e26240ca86ad050a2b0c1a1828307d90a16239847106460eccab3428383d222a20cac0f713ce009c4c480c50e0a21e45618961066a06541a582d90b7a276c2e289d3251221444148cf9129e0ed4160934b03c2233407588ee832b24844b081951242083c4e94195832a26b407b89e712c21a3c19a82ed018a1c1443c8ac30b66170c4ed8855043e1acc27b84e30d8a23344dc8851020210644148f3b0e1616820cac961050606544904283818a03dc382887900ea17142e789d3080621520e1c1e907d906561058939004e2624078838511dd03de382819501ee06d617a81b481ef031407b81c309ea26a43f4895c8387278438e89c481ef172c2e080f713a601d44ce8403135a0a0c27389c90a8e26e207bc5c100e2065438280c50e3a070c4de81b50a0617044ad84f501ed070e2e580c50e3a1acc00c801f07f6070c11d8283134613f427388c10b9a26c42dc891700ee04044df805b067a106410f932317c6) (q (ReplayFast.packedGroup 6 0xc2c286438f917a100c46142cf865a13fc2808067059e0e3c351889c871f0d6c45280c5071e1c8c2e189d0871f2294038806710e6170c4ea438b8d461a9c4ad42cf80ce0b3c07880ef115e0e4410888b2859f019c167895f119603b41c788ec859f0d6c0628723071622940388067116e0b3c467438b80ce03b4440838f111d0de620c8d7686eb0bd43538684868f1cb4062432d865a031219fc3ff07f218442ca432d865a0d1c449833f11350dce53f8984868f019c34d834711350d6e1968892868f0cb444980670e4a22941a0c37911590cfe39688a6866b01346e4432f92fa151c4c54305860a248a196ca6f00cd0c7e36389c486271a6c439430d8d4a21ca185c0750b8213fc0844305860a152c47943058a8e0b2448a42d9886a0b62176c04d1c090b662198d6485a70ffc1fe82f523810b360268eac844b0ffc1fd822485930ff41fd811109c10b0634680b28567507c7444027804e008c4c440f7804603dc4f542af820e33ca156c5f10c810a1e1398de4850b096c2294239893616b2113c48124e9083e1a7884683cf11ec90740ff81f603fa0f0c49b0b5d008e374802283ab005c8f241cf848a21c20d9c51b2849068e3d38c5a832311a48e2414d89165522017c1a1005d048624a94c8821f054c7f140f987e647ba07ac25b0615038e3d383e280cf22a4011c0f9018a03d407185071586019c0a68473004a008c11c83bf04a5008e06280f501c6009400c801f0046229c393937481f3019c0c880e381c6140403380f701f2233c087836b06de07544b1410f81ee0534033810f01f2233c0908171070a0db430b88f1026e25d207cc10f02e203e4033814d03460e14540836d0c2e21f444881371101068e0a6806701f2038c0d181cf159d068e1ba82d305ba221c44585c3041a2272087c0f900ce053408781a306ea0ddc1c081b305a60b74443888b0416223a0d9c377039e0dbc91141a381c603e4033814d01ee24140d183b707da0d2c1a1892312c6170c10789d4821f03e4033814d01ee043c48283b703461f140cc41a385ba22b2087c0f900ce05340878287039e488a087c2dd110a197496440f981c6019c0a680f7003e2794275810f0d6226d407c82ab036625741b5838112de23ac1bb82ef0a0223241a08101026e23fc9648627199602647cf829905ae252c48e821d23c104de0d1813700e506ce07181b30a0223220d9c0e301de0c120cdc473004a06d2087c0f513bd038e071810f033603d403380f713ca0ee40a683ed0686257c1a688cb004e299c1058935070a2a820cdc0f501c6043c033814d08ca006400f846b0336247c1a582d705820b3405980930486183a0cdc0f501c6043c07b89e500ce11cc012822b033606cc0dac2d1049d06ce07a88a683370ffc1fd9068821f019c07b80f501c627941ff83fb0d1203e4087891d067e1b1442887bb033641a44a5419b914a0b4449a820b1e6225741b5896e821f019c0a680f713ca009c344899901f20aac0878473004a0b04a89410f87fe0fec1a68a671192495c10e821f129619244eb40f980ce03dc4f283b9029a009c1f6834d0686299c464895d041624d41c28aa881c703d4033814d01ee01d403880e306960b641ba85bd05820fb44f489dd12a20edc1d982850d621a24110890512ea17140d486ad12c60cd490d81b481c703d4033814d021e06cc2d980e3123e246c07c86890d620ee442387c5039e0cb41a68343121222c4485822105da1b14428956b11e603ac0cc816711a5038e071889505ba0f64423892b06860782071c5b307721aec0388075004a007c0f3834d09de5584423822905560b741958107114e1a2427b80e303363cacab2419b833610d444c88851076225a0f3c5b303ce0abc2398025108e073c1a1895f041624bc49b41e78032007c03b868903ce0874113884706860acc92b82ad05920f6496380d48593223c4458385155d0ace1a188b7041622cc540887c844f0aac16e925710f9079e34481e705560b2445a8949043e495a0f3c8470686073c49e88b5041624941c280eb11ad073e423831308e60094a3d86430dca4ffc1298a8115d106ce08780f500ce053407b80c510aa248c0d98963039e2544ab0834d119e082c49d838503ab03ac47841cf81ee043c06280f510aa248c0d9896313d21a24033814d00ea08740e7834d03aa0fb4169820b1275075619f86b1076e0ecc482897509de26ecaaf8103264a21720e7c923043a006400f88cf00ee495c15582ad115a24ec06a8613142d06ce07b80f513d21a240388067029a11cc238834306d61aacab086e7050a25447e283ed043a0ca4155822724ae233a087c07101ea019c0a680f700ea031408789e90352275442a89230d1206ccab08951043a083c4b186ad09ee0a1446783ed0556495a0dac4f7119d06ce4ea89230686083c4b1410f8366006400f8067029a043c1a6807700ea06d41ec80d5276a285a0dac10f06862a1444341b38cfa019a087c84705a60b74443889d041a222a07ac067029a03dc03a834f01ea13d408785c109fe06a442382dd0211043e07a84ff021d06be2c2891912160844483410f81ea13d403380f7021e06d44d789630a0603bc467410f81ea13d4033834f0d72053403a8847055603ec53581af039e2384087808b07022b440d941cf829a019c07a834f108e01d40d781d509ea) (ReplayFast.packedGroup 6 0x87c77a421d87f6157c182832f0e4a233c4dd89dd00b60de200fc1090032007c10e80770b9a172411882cf021108c60848019003e087403b85cd08e611ac2df864d00ce024406580bf0d361ae40ef8fc50dbe00941fe823f018a23549ff82c4843b04ac04841df812204240e4806707f603ec1bb80bf02560aac038831b063211cc00c801f08d601dc2df864d13e1075e0ca810901921a6c04886b903920fec36c887306760ddc09580711555065608480c90d3602440e480670032007c1fd81dd03ae077c06281950b92170403b88d506ee21ca0cac0c50122019c0ef81c503ae077408480c90d36072400c801f07f6087403b837710e60c4c2738113032a08c210ec0c502121a6c2e6880b11a9032601384710122019c0ee846503d214ea048c10900ce008c04880f7004e083c16e89e081230244084806708e600941c880c9069e0dc2064c091072204242398465063a0c2c10e861f0a660322185c31d01220cc4297830a866314cc048431d81220e4408486b915a2313c71440c98212072410e8ad101910c2e07b80c5039206a40898725071208c2048c0c5012201c407d81db19320f444c240918212201404842cf89ea0d1a112c6b91c5217f40628471003203ec0ed80e519324fc463a83d111b6055489e8c288423088c475409182121ae4033809101ee009c10781db05ba29aa048c2110212072403383ff07fa008c07b8027041e0b44568839b01221a7c79942118212019c23980250692084407b80271462083a108c1090d720bd41ff83fd0d421a1436f83c2832b1c940d441098212065403383ff07f2031407b86a304221bb418f81e903b60b3c16b834b03860c8c11242cf832a031410886ed063e019c0f481db021203dca8b86a307fe0fe4112ce290b29076e187831903b508460848195059e03da084c19502120dac1ba4109863a08940ca806708e611ac08481e90616177410884a30ca5042618e82250212065403383310a66078c1c5c0670032031418f82dd01aa2b8c0694331860e08940ca80c512520c7e18f89e4863b0424112831d0a560cc4033437582b6031218ec22507fe0ff418e86fa86d704242958224863b0424112806700e21774035852b063a0ff41fd953e86631af4508830686270c4c4e5833112090c4e18988fb0a8e23e2189c54b0aa226c2112c19501ed04260ca80f7039206540d4810908e600941128a6d0461089639180c48423177411285d2832b0dd4108819506261774033802706d60ee416b81c286ef1dcca794375832a0c4c163436b804e0d2c2ee435b86b610d42198d7e86b735e421c8eb8868f03240e4434186e6031219dc3ff07fa0dd2189c211032a07243e1830d0191084610887c3067d0b4e324824e826f008c03381e907720b441c2836d11721f14477837712e6233409b819912050b1e28380c48423008c4f081958d76019c239846508d601c416382dd0046084419f819512c20d0c1b582d3108e25cc36681a103a207747e689030ed623ba0cac06700e20cfc1ec8473004a0bf4372819485fb0bf403383d9004624e442d820b12410846163802300ce0f64189893913a60cec10889608677019c1ec8473004a2b02189c067058e0f6416dc473004a3ca412742c780e2072403382c7004e3ca4439830d067e1a1c353810904620cec16d8957134a250c108892d05aa185433086270c7a269c11087d910dd0b6e0e486a700ce100c1c580ef071e07940788313072206bc16d921e865b476c78e946c8627237c20188e4858f01c4163833f004d0b1e16381c900e22604201831312f50b1e03881c9058e0cb4062893f067f1a8c439432d80e226f420189a306270c3401342c780e2031449f872d10e61a943518108843b01c418941c9933201c410e81c9058e0cb4189c313004d0cb60e4821d12f226441a3899a858f25e44c8899f0e4a031210ec1c900ce08740cd82c7077222e44cc807110e61a9434d8510858f08740e4899107fe0ff44cf899900e20314390899b0d721a6c34286df08e60094486423b812e54f20cdc19b00cd06d616381b483370b1c0cd8066839307244cc421d804626720edc0fb05560fb20e4c1c91222076c4cd80c50046267416789930476087430a86610bb218f44cf8723070e25e210ec911043a264a11dc06705aa0876106892a83b7244403380710aba0ffc00c83fd003e1ae428185c109da08ec01188bd00ee264c4c78697133a0cf408086b7095e1a6c4398685133e1b3436f896705de0eac185897903b60b2c4a0821d28fe3b720edc023133a1ae40388e290046267435c807107fe0ff434d86850dbe259c17786cd0b82264c33086270b72076a185c06708ca006416e81e901aa0e241c38096839307242e6899a839316f403382db00e2008c4ce82cf132607244bc81e90696217c1f68661064638a20e4c68b00462674062822b0392019c16d807106761c8c362899f10a23ca4439882912821a9c110895510de0844313892b0c2a1982167c6a3067d042616789aa80cf2294196830b0212225c452807100ce1a94439835b1f2e0312185c4f506150b3e4cd840313a104262608075059e0cb41d18503068204221d1c2cf065a0e8c27683a5068213041ad8075018a22740d484030e46266a1d2c06707fa0fec36c871686830d6c0628a47114a019c351834087470b3c26088a5065a))) (q (ReplayFast.packedGroup 6 0x8c601c8ee90fba4ad458493e6820306d42438437020208c47318283044a36b2141c101046206d41418e63090e10dca404283a3423972080c231036a04046d6807d007210dc1f99295266e30ac42487fb04021d1c39b80e100bd040608091eb1cb904060808e650072121c21b83f3108a1f8499b941723621fdc3fd8597045615d410287470cb20a549f585d70abe13fc4e08628820300e4243843707e621143f09337282e46c43ff87f70ff6166c11b82050982210c3ee874724b6017c080829505064e6403980810c510a0e3f88c8519021c24314807f08be11741018e8f075a15742ab423b8a12172c2854231a37e06d2117c55f1ce1089612f944883c752f46d741cb88f208920dac1cb036a078c734847908960896267840f0447005ca7041e383c636c40da81cb0cba325405284390e7206c473a8ab9043b168c0f3c0190bd6127c23f8bd121d9078e0f381e2842300cc24687ce83cf079c73a81b50c4e072c1558c93191e10e42c08f0f0fa63ba48138df3091a00cc5ba95690136027411782370f3d079e0da81cb0cba325405284830bd609c430f81d703ce15d46f98e69091a077e21c9416836b39dc0e581c903be36c410884391cd2435473a825f036a4c5a108d44b036239d486a8e6883bf08440e58e77039237cc0198c95014a077c73a9543247239a413a844b005a11f4980909b04c617ec60a41cb992a029472f81cb087239a410e8db1226a09643aa8837274239d423c9317099e15d42c885892616182c80892211f4508760e582118872078e8d08e688397397c11a805703c639d412d8f071cd24cf46f982111b6203547b78f1503965122108c0191cbe39d412d8c95014a11f48f48211093e086e15185f708ee11f4016844b21363b54371916c8423511c73b820f906612a20f1ce5f046a015c0f1820f1b62035412c8f6f006200cc8918df2841f078c72f823523d639a410795731be5083e00c8659090617ac64a80a51cce3d4478441e39cbe511ca5e8db103bf511c8f58e6903b746c4a0b81d9898215d414341d7817a1f9a0e5c275090a4f820e4c1cb204e07220e5c627204e495412b80e904be504c73a41c98c4e495407481c9036b021c3a887d70eaa20dc2ba81b522ae39d20e4c0e903924c5c73441c989164dea0dac5750b1e4f3c73441af818249846ae41a9a962080a0cdc5f104a9065605f933a82b70bc41798732826f1ab41a2830082271aa47ef410985b23a4421c8d6281fb49f43a640f7a4163a8a064d2030299031628f93c0812f00647fe95511db5024621b93f4811b0b7c0444075809e491c24e8275262a10ba036c36102be50ac12a4067a7ce540c043402784ce094a012c75700e5007e35f83dc803301d400c801f004d008e24393eb094d007e011801f003200944f384f900320322012c01f09a21b0400c8471004a119429d838112c2019c1ff83fd018a2b0c79982fc80cf1b040468025803e13d42798108803f0f1c00c8067003e0ee4036819b004a04dc0e1802312720d0c533820b12c1023600c82c6804b009400c806d058d009600f801900ce11cc01281b5004626b41dc8067041e22e40ee8283119901b600f801900ce11c4046802300da17042e580fc80db008c00c847308ca04242e785c30c4624845758938803f03dc00cc01f00da024400c8097018900661c48019012201b400f847108ca031418f84f90a6d006600f85cb032a044c048806d00ce119400c80c502b60e1c16e823a832b065400f8113012201b4062815b08a20e2a0cac01f0b96044c112809100da0c7c062411381224a0c048806d003e019c27c84e5022607441894113812201b41ba409791aa172c0ad409193b214bc00f850109e60cda036c06708ca006435d86d9067602440368113032a07a41c481db012e0cfca9e82d7035d065636c806d0d760cec0ca8f3d072506562978113803e06542e8806700de044c036809103520b5c1a041a980ce119400c804d250e034c0b48096832b01b4048801f00ce00640ca869b10e603ec96382ab08a24a1a0cac06d01220654089847307fe00941fd82d30ba906561ff83f90ab5044e16d806d8122019c03682d50cc20dec1c6406d803e01b41c884f909fe4a0a036c0c50d761b6419d801f00ce044c036838707220dcc475852b0445044e0488113009a1b6403380cf01163c7c00f8067012230c406286bb0db20cec1b988eb09e607941114113818a1aec36c833b003e019c15582d101f60dcc186850107220842048c46501220aac32f80fb067e4402048c01f0122173c2e881950352140408941a98d761b6419d8868832b007c048806700de0c34187831b048d024600f809108a2007c27d85fd061a03941fd8ceb0d761b6419d80fb00ce2fb441190e5046a06bc614890b1162022c0758aa48123007c04885050a0221ac089c067018a0dcc1dc88b8812311cc1ff802507fa02442c686191041024635d86d9067606bc1c882231549007e0eb801f0ace024200fc1090d361ae40ef8fc50dbe0fec0e4801f032a53ec04880670226235449381e303a20c4c27383830446019c7e381d90a9623c2089c1c907f653ec0ca80910212019c2e685c10b72072c0e8831309ce086c0d4854b0225072e0e581ef09e20c4a0e5c1a100ce072c164821d118226c44b589bf122e272c02d833d0d6e040417d82ef0756) (q (ReplayFast.packedGroup 6 0x86ea0a81cb820206bc6d88e5f04b2072c0f1cdf329a20b920e5c067035e355c64a80a503960574734802b089e078c24f847910ee103c2c88589099a149c292830a83c7019c0d78d5703960574734844f1cea04046d88e5f04b228dc73b41cb835e325405281b5020206bc6d88e5f226a1d3c3fc8e7729a2477a0d7c1e30896086c0e581ae82f3095c74e901706ba00740bc42b986c6094a0d7c1e31eb606ba124c24305960a2c1468adc835f086c03381af03c604046908d331aba01f41248d5b0bc248c412f874d05ca3e6423c84cf28de15748174249843643540f1421b8492019c10d42498572092412c81e3090e019c05284791eb64c5c2678bd70aea16442c49011226a3e8c3aa855d063720dc8aa421b8436354a189d01105f1006600c8fd8861b00645e7430b803240ca086c01902190c1600c8c6685fb00644f142fb8032442a17cc0191f710bce00c8f9485c3006436d42d780323c32167c01908ed0ae60f180671eb64e846ad424980ce0404690821b9eb6078a0f6c22b047e091415c901320f5078e0f181ed28e6121c918874f0ff2086a0f6c1e30202019c6908f411b5e17f40ae82cf1b19078e03382e103c607b416b8e6c83db50540f141798486405c00b817883cf1c0c17941e385c2078c736824903d9078e08082e103c610cc72e847f0e06079c73782691fe5079e89a874f0ff2079a0f1c70305e6078c72e42f385e6095c0f642f3a49e0bc63fc8ffe83c7121c0f142e1820236d40808f411b5e121ca0b82dd8aea0b6e13493fa85af356c0ae91fe83cf08bc8ef41b5803219642f5847f1cce079c7a8866d0b464aa42b9410185ae06d484281b50902040403382db234a355a16dc481234a121c2408d331aaa10cc16e8d5d2a86356c13882da836b0b847ad82d705c200b48e580731e42054408080671a6649a424681b509510b8616b84810efe0b82177c03f01b60b8e86290e085c3120408080671a66355c6a98d550866076c6ae81c9165a356a16bc10100ce0b5c0638d331aae1204136816f1efe355416e8433091a3574aa182db1ab50b7616e81c91ab50b76219848104e243344f78575080d0b6e2f8865f1c66187a16bc10126e2034a169c27d24710a0e7b290d6843708bc25541db9f0207569058ffe839310cca42400f801e116484f41b59eca1fda080d0270202150403381b5020202e400c8bd708fa127c052821a820306d431281c9036a019c6aa8101009907260da8067014a02e45eb8d5501ae01320dac1c90a8206d42fe804d00ce4dc46aa41b5839215040da899702ba39b20dad44700ce355c6ad81b51aa9072603380b9039254248d08d548393019c05c94471aae06d48f58d54836b10cc0ed41359f3e0074a704101854607543ac40d7803217ac2418e670cb2127c0f38f510b464b0c88a8cf480cf035c08081b5090e10dc09a81c900ce089414142d1889640ea141c627055610dc6078c0b04223632033c1b50202035c0e4849f0506097c0334283836a035c09a81c9093e0a0c052801908f2304465e9316846f08dc3fb42cf9b5e3a849e54283890e10dc1128487086e0a0a033c2d100cd0a0ea408dae846f1f7416941c9826a035c0da843700ae072411b80cd050601fc01c843707e6133c98b844b059e290c2ba92d727624cdc91d87f9040225da167c487086e08946db42839bf2512c6c64237826a035c08081b5090e10dc1129254839306d406b8101086e072411b944b2a8636ba0e4c0d70202072492a88071cdd04d60808135044309b478c92c683af1af49ad4093a766004c24f80bd0cba1f9c0498469252504d606b8101036a121c21b8283044204d47f592d70ff21fdc77487dd24b6075c8d08df0844310dc12b81352a864b5c963802d044237c20ebc07f23b2153407c4135855610dc6518ca7042237e206bc1d7020206d4243843700ae0b3c6da80d71d0204d40668df7036239b416b80871eea40243a6855d022e1f7492d844b099e436216bcdb504ae3a741718361045601cc0ab9186826b035c7408db50072121c21b81351cda0b5c20f42d98fba1d1c92d805f0896408a16bc01908f2127c6da82571d3a17947dc836102e2144c99f8072826b035c740849f1b6a04d4169d3e705a3165c9d641358fbe28cc3f140d79b6a10dc0748df721161d3c043808500fa00e41f98845266e1fdc40082011dd21cec8ec80d7026a4d7c039421d8bd6197c24f8ab925260872167d415020108de6db81b11cdd075e8d08101036a075c7369027046e37da163c5371ad6413c9539010846f10dc24383f3007201fc25482318ff21fdc3fd87d50e8e101ca92840483af040432f8271090206d42438437014a08dc7f990cd0bd61a8c37b85750b0e31a40eb84a7059208bc21b840716ea1f4c115823120f2192c16342c98abe37ea0ebc271219a15d42f58ff30cbe10dc05287f905921f5420381d6846f0404138865f036a121c21b8283059e12a4110c07f0072121c21b83f30ff21fdc3fd87d51dd21f740ad87471de247649f3925b00c208841d681030d6a08dc3dc882f05a218ac2a687b285a339bc4128406859f10dc6fc8df125ae00e421b87f90ff64fac3ea874705f2101c030820d166d0b2600c8039086e1fdc3fd907904621d1c23686470db2018411582c683af32340eb8df0858f3c7c17042c587723bb2141d0270201) (ReplayFast.packedGroup 6 0x121c25487f71dd200fc87043e38876117c20083e308ba117e21d902b08be46fc6a6445f82d610ec240845f04d60e3404a93f90176196411a8de90f5a391222fc43b20560e346a3443b82d210ea22eca2120560aacaae443ba95210ec815848708ba35c42108e0c88bb40ac8df8d3d02fe5364516443ba78e40ac21d83ff071b0e347ff443b84d605ac89e80170be21e0a210c23514e1107e13a8f2682d305a49a34403a37e34c21ffd1bf1a6d0ff62f1866e87f746fc6a343f984623ffa171c03f05c507560ea935487bb105c05e43d382fe28b2048ce03012234f21dcca891a6d0e3eaa18dfc866f10cc21b8d3684e3013411bc8451ac1078e24f82f88397019c05e833b04e20e3c0e58067017a0cec1c781e31eb64bdc8cf8d1c8397019c24f80a5046e11e47ad844b262e16242c881cb178a0c4a0e5c479099e127c0e5855d003e0c4a11bc4870ac208dc692845109561ffc40087ab0f1a373c0608dbb04b60f44a0082bd04ea08ac7da8171151a2d4c08b83a7153508de24f8437237e4d5c11b8dba84e30e3c0528271075a372c19b8d96875b19642f5903684e3127c24381b5186a372c23c84cf1eb6112c98b8d2b081e16242c884370072005452490110e8649343ee82710be506d624f81b4871f07241c743aba0ba1fe43ea93ca871f1584052843320ba44ec0e587f90faa101c2ba8381071e365c23f83a58bd61964381861a871f127c0ae81b58bd6196494981b4870334ac68e8bc503690cee05e80670676467c0e48381014a0e3c1d2855d0aca11e42f084cf1eb6112c98b801f0aea16242c890110a6a1ba430188370ffe211469743a59eb64c5c2ba86d504b60e9407492f71a390e9697b8d22871f36441d2802f1b7646fc692845104b617842fe848723be1ffc3d5884310060e3a1d3c32f26bd0e3e6dd8dcf0cc21c241e886310e620af42cb86c12a990e066e68f5b25ee34b219dc381067602f4033838f1b960cde7ad83371a550e3e05e8381067602941c743a58aca373a1d1d2ad05ad0e3e04c93a1183a0e2e250801887030ee419d434785aa2d0a19dc33b00ce02f41a38ddf1b2e372c0748f5b0ac23704695843707010d1e05e8347090e019c9d085611b9e1c2440982ad1b410e0601c8378868f4e846e6433b80ce02f4219833b1b3212849ab83470fed0dde28f82d6868f1fc42b08d97090e366c38482d70a26147c2ab81751b150cee05e833b068b0b74a0d42ad8a3e059c156433b8756377a05ec0d901790c7624083a886170d1c6b84271a7be496a06cc067233e019c02081c9090e4bdc3ab8561234212ac3fc877923160dda020c067008244ec1fc8337234245743ad877907a646e4861918b1a8d035e940802907850106052804101b2035c1c583a3093e3d6c228834481af02948d080d7076634da06cc0670082029406c8271204e0e2a138c31d218647ac107cfe11bd1036601c843700ce01041d38039086e019c05291a101ae0e946fe404180ce10cc18580410902036498491a51a79036624082712a6242fa020c38f009a34f44278029009a316462a8e030866120482e87f90ffe1fec40087790faa1eac401878d080a101c2608697098615ec02080d9231637b40b2851f1c9a14f412b86e91c460f4439782bd0e0e08b41198ef681af17ac32c80d7093e4a4a05ec0bd075a019c8cf806706761784915820f2342121c1f98381290e00a41ee8dfd1bd2031c8e543dd81d24cbc71a4381870203a469b420f8676121c12d83dd005a21d426792d5086215d410743dd80ce0cec91585e1090e0fcca43875706ef12046f483a91a8d0cee240833b06ee46841d48d72867746fc1ee91a106750f768d08e8c875b02f4033843308c210ccaa185fd09022a241768ad3234a17f49848d3e817b019c05e83ad07ba0fe619b937107450f8e8d08e4287bb019c89d80bc87b310cc7ff951d0fed0eb605e83ad07720f4c05291b904e2026424091a10cbe2f842f8821b0c42161c25090ea87a709aca7b80990787034c02343b98866118403343b380524a021d6c0bd066e019a1d5c0e9009902f613380bc875302e43bf4375a3423a2a05ec0bd0902019c1ba838b1dca0e8c21b8039204e0e9e8d08e8b16c60de21d1d1a11ae10e2e8d08e0c86eb02f4033930925ee53dc69e40bd874602f413594f706ea409c1c54375808e034c13585f109020294381928102de011c7eb952b005a06cc055858d0b0e2f8417d40bd8746019c21b8039017a0dd41d2c56106f10dd601c843706ea0a521d1c38f00cd0e4e2b28d40871f10cc2b0905d071b1fe43ea83728717468469b40bd84e210dc01c80bd01d240143a387fb095a47ac70840bd817a468470740bd890202f4259809502ca3f847224381a34235821bcd2df2a1d0dde69f8f5b1c1d0dd6802920709590dce381827302de4b321b8c26106c24cca1b5d1d91de205c413a8715029d07b602181ec86930a2403343479c1a030474543458052383466f931a8583010c160434187a2218a19fd0271a7d0cee8138e0e866f10dc23043319a7a03a46c2432f802a47d218fc7fb0e8e00e488187f90fee1f543ee8407207a1082185c30b1ffd0c761388092861700e421991468437120c2f88f0883c736449e482888397046c1d741018eae351a033c1af020236c40e5821b1cea097c0338d570182078a165c575118d)))) (q (q (ReplayFast.packedGroup 6 0x46fc68e8bc30627127c18943b99b22306c6dd8c1d07ba03e605f9127048a474204ec3b908d602740728f5b007e105c07c8e8b0bd619642118465a2be019a211cf5b196e11da07cc03f082e0d2407284511eb604ac2b3830701f217ac32c847681f300fc89a874d1dd24764870817108ca390a03cc07928d204bc09382a108e5027623583b91eb6097c2288099082e02740348cb724621d3477491d922ba05c4a4980670a3e05848108583030e04ac2b38dc51e91027601f807f0c4e121c1f984170512019c2b391350eaa1d347d187ab1dd21f740ad809d23b209dc13d81710a92108c35a80f904660af41e3816d1e9111ae1dc841708d6072a23bc47f0ace1c0c0b690e90c3511ce95890351fa911c60e7832e88d700047ad812b183a306c228803f090e373c2af84ab0fee3ba48ec90e102e23684232c51f02c240842c18187065e0d9c80744038abe373a1fdc1711f3636821dcc3b907f6100c6b08437196a32c43138210880700fc20b9317080609c421b914900ce4e8c16f92f4880748c412f874d1dd21f742014461a0224552201d1d9007e121c20b915d21c2019c9d18d45086e496c2a48f7487f70fec65c825907ff530c6ba43fd83aa3e8a1fdc479099e4e8498b844b0aea16442c483fb007e105c65c82591f3a457c6a693a300cd0fee01f848704ba3e8c833855d0eaa1d3400f88371dd2182c04e86e917aa4c321dcc0010c4e105c0e583b91a46304c60b843704210ee600083b907bb46fc69243b98ace133c98b844b003e16442c48001237e4e8c5e18d1f05c7404406d905302a20b8a1c7c25f071b530c14a436b8aca0b9219dc25905c90cde807832e842700048df8dba81f31f7401f83f30a8a15240c1868107fa108a020c25d2891000604184170082000206cc7030cb502f624080919e3246aa020c083082e05ac0e540018396411c04884330002036420b8437017a3582000c4170106000481581ca8003024421b804101b210cc20b88c517c2020c19d816b0ace000483f8d708003036404884370082105c041833b0ace05ac2198d7304b60004a5483b88003120403f80011f0251dc3ad86e92a1603e206cd269012101061098091086610dc240841724d22f8446280d90bfa01040b5856721d22a5206cc41701060364a5381ca81b302449348083082e0cdc0e5803f00fe0244219843724d235c41f985f701b20fec06d90e102fe14643ad8779002205040fb82671f950366219843724d2120412d856702d6105c4628be1090e147c9cc853b0d4a132437480d9095607562af8d7481b31fe43fb8f6b1dd2182c1b5857506d21a142d182088123020c20b80d9012240ac19d409181b20754041841708e2075404880d908d50246048840307ba10ec06c80910806075420b838d00ce3d841c78e0487bb0ffc51083dc81b30364109c417017b40ac05e40d988c2105c05e8403012207540b2851f0902121c7b08dfd0ace2a72048c0912056036404184170675024606c81d50106105c048833b082e3d842324091842603640ea8083082e0244238cf610675084e06c84170106084c510833a84273d6c1ff40d9882e084c81580d88427075420b82131ec20362109c4710122100c24081d50a3e059404184170396159c29b853b0982132437b81d50a3e12042f582cf14760594243826b227a005c8d8939b189619144168a8e8123100c0ea81650a3e120404184170122130429b8567039502461098e0d217a0242238cf5b08c307540b28f210a3e120423081e301a5118623081d488d7105c232c51f09420c121ffc1d502ca147c1ff446182ca4152201c1d502ca147c243803f09521fdc774809b02e2052400a93ed0296105c04181cb0902159ca5c43ff9e42414c06940e181c200421bac58f1a7909c62c78d6684272a241ff41d5880609c40ea821309020dd42fe84171bce013471a8a210179100e201821303aa09c475093cb234238d2201c48106eb020c20b8375039509c620b80bd207209c21bac16b1a2d09c61388039082e0dd499a806686eb075410983751bce2884201437580fe075410982711c7600e41f991eb052a38d42af82ed84624172138c21303aa0f74815816b1a8a44dc6a641d5a7a6120420b806702d6345c8d081d5082e019c81583750102084c23085190bfa0fcc138934105d909c62fe83f31bfa3a343d1827088c3075420b806704260dd40b58303039232dc6fe80bb24a6127c80a845f8ace2ec20ead1a1007e036c1ba80810426121c1f9845f03aa118474684a9266e1fe40088201040a4ec2230c1c906e90756313845f0426075465a8cb10421117e20b80672056084c1ba81c91ac10dd61ba838d83420f721bac41700ce0e34791840104260dd45108f23205655721c6c41700ce02041099039071a10ec815821309020fcc3818273278e34d46fe80391fe6381422ec23125ad0e3606d902b0102084c1f9803f071a359c1fc8e8a871b4d8400b82672056084c1c685f11ac2094c1aa8c628807084c201843ba77e380a201c213071a09ac6fe83e381764b2a109c417042602f2169d235291a1d6a109d1a107c640ac21d845d0072121c25487fb0e8e17f415583fb009a100c03082d30425117621d83e320562a246a3443ba37e020424383e309521fdc2fe902b05560fcc21d83b91f5a02ec02680132246146493e8d728877) (q (ReplayFast.packedGroup 6 0x5e423f80d882f3097c66f81791ae1082e23c93a11eb6133c2258d4d081e00549af4201a2b6069c12f8257082e504c100420787464662100c25719be35c4721824308a24d7ca808015049251e20dac257082e019c0da820108f2133c225840f002e405a100c65d2a520aacaa9830a836b105c03381b527423d6caa98330836b505475980e91c19040e07084172662019a070c10301c2027432f81b51855040e070809d21aa040a0dac25727f1040e04e80e1086e41145f0865f05562f64073c5f108ed038604e80e10896040a070c09d01c2039c10081b51856095c12f8cdf07d2068c16f8848840302741218c2b04ae097c0479410836b121c1128d7081cf10c408180e6808b19741558bd9048600aca8b804482070aac5ec847281cf10dc8228d7104be0ffa070c09d01c206d407382770186197c2439449266e095c106820b05d2297479c8a3481cf0aac5ec8567040e4e84625884902a243a4a9640e1836a038404e80c305562f6424383f30206039c2439449266e095c12f822b011e53a2070c1b501c20272073c0390ace121c98b84cf089616442c4801f2022414c0a880850e9a0b643a840e180fa121c1f992952892039c3fc87fb00724cdc42487470402038402f41b5813a10dc0da820704ef030c060865f2742159c6ba82138abe2952103d045274234da0dac437013a121c1f980e70207030c06082ab17b2159c081865d21de29542af8c008207030408181b51ae6157c9d181e785be509a0dac56701861c242af8a5b284e1aec07182de820735d46c48d872746178412f81051aa1039e1558bd9208a159c69b8d3d179a11e498b84cf04be48c42ba85910b121d54808831a813b027408180e7082e072c0da8433090e076e8d884c10ace31e20dac00103923702073c0e7013a10cc0f340e7813a10cc39c8103080210eca91840108661ce421d86f1007e01f41f9941b2116081c3ea801101ce10120cac1b51b35040e0ed809d086648f40ca91bf020600046958d2d0cb20274072841703960e040da83d9019e0ff2081c09d283615d47ff87f7086648f40ca810305b6095c7748001042600fc77882752a0243846d34103813a3ffc3fb87dd1dd21ffc3d58433283615ec2ba81db247a065400083f3068a01fc01f8ef123b214fc935815b04ee09ec35a859d020620bc3dc8233057a0f3c16d8de0868b02740ed8417032a072c2198487236213041ee941b0aea10cc000923d042611fc1d28d9883b7000404e8195086648f40ed83450425106e2af83fd8ace29521eec0bf0ace04ac22891d118de292a109c04d1b2d06562438819013b105c0ca8213013a072c0008c1900d20ee2122d01114b102760ca809d048a084c20b8f5b1ad210dc01c914907ba019a138c25f22f1091620b83fd00ce50bc2b08213099e091423c819508964c5c9d0840f002a09c412f935f1c7509c62ba84871eea1b5421b827087fb084c0ca83dc848b3d6c109c195000236ec2438417042633640334213996e00046dd80690ace084c12f8e8b02da41fa109c0011b76121c043874f0ff2108c2554195895a084c89a874f0ff211848ef8259090e5124218874d1dd23e041fe8417083603942ae91350e9e1fe4994855f00ce04ac1838e11017e47441158245047e3c547c181948837084c12c91350eaa20dc23091570afe15e4a3b83f30e9a01f493e86d1090e210c2f0841d0e9e1fe48ef94490abe32ec28a841b02b6218a0cac275032912b6109846107fa44d465c874f0ff207548ef4125825a0494806446187fa027410991350e9e1fe424384ab0abe3ada1fec21307fa3d6c89a874f0ff20964243944908621d5441b8cb92aae03948ef855d082e133c98b93a1003e16442c490111f8205b4033814d1b0d0ff6109809d226a1d5441b825919723d6c1fe93a11b090ff65fe8bfb08f2121c7d1855d099e4c5c2ba85910b1211821c5c2ad05bd0de69d182de856b15847d14213813a105c0e583fd0002373460e8c1b0426372c15a8d2506f202fc8e88245047e3e0c7c543798002307460d841707150ad600084370072100c1bc42138ace000460e8c1b07e6084c12d85e11a4a04ac22884ad017e47448538245047e4bbc7c18da1032a07cca5b87a5056912b62f08001090e105c6c893c91f0209f43b08ee9237a1eac3fb82bb09561c946e743fd882e0ff40e5446b8abe37821fecf5b237e00045e18bc507734c5c2b385910b1211aa1bad0b1287508de28c92a510c221920dac5fd01ca06d204ec37507720274243841707fa01a46fe81b51d1648c43a787f9046e019c251d549052908de1fe8dfd00d206d474592310e9e1fe465b80f9046d0ff620b84a307fa0ed403343fda24a121c65c8bdf036a0ff46b844a3a26a1d3c3fc8487203638421dad42d22690ad61e38275076a4d7415a4375877202741ba844b08f2133c20780131eb6000420b83dd00ce035489195531a690f76034848486eb112c23c84cf081e004c98b85890b2215d47ad800107ba128c06a912319720dd2251c0e5090b112c239c4cf262e16242c88567003e11ae808816d1f810f7624390671f4609741ee87550aba20dc00f860b0dd214d462b90108847157c14a43dd890e10dc02043b9882e072c04e80010772105c0e58567013a133c98b844b003e16442c483dd08f2000403483131b1d0f767ad84790002) (ReplayFast.packedGroup 6 0x522a2b9d1570f6a1e4441a421584b615cc7ad93a3262e15d46c18ddd1d7a395403e906707e6123c28c85710eaa1ed470f87931d9208d410a82a30fde07dc37a45739eb615ca2bdd1230fde0a8ca024573a62e15d46ee8e7f1b0615ae08d8c828ad349447644137a54604dc03b4417888a169c63585d3045615d420b455b84ba4dea2a9c5a7093617dc04b455184b616042db454d8052215a1d8c74d108653ba1cfc49d043f3f9c926403b84ba178413e849919860e7c7818f591f0247349b68633043e4c8c01d83b10f6114fe8e68763028d14ce251939d093a4432296c1650a3e11fc9f480951f12034c79280a9060914ae26b85970859149e22292e08a4b309c67d450d8dc21c4c37182ce897b1ffc3fb88430fe212f2285c70904fa298c9c58a2e894f0bc48ef424988fe0924381816f04e611bc0d982fd0c3910be5df8021094d0bc624e804f0e1212242af87f705e2464c3f882750b2e3f6c93c842e8a13056406442f1893a013c2af84950e121ffc3fb919310861fc42cb8203085e116c17843cb80023a1a119c0bf0e324e2c0c7933a831b0634767422d88723dd20c1c27d092a1c2409c8259226a4f6489787550e9a08cc11687ab10863ba415d8bc10c6a47341e586b50ad6167c0c187b08a0f4bb486443fb84fa157c244936709561fdc77491cd22560fea282c5fd01ca07a60b681e58ace12e20c2c4890342509c172815104ae4e545d58a6303a607a406781e5166a2e1c02b8abd030a060c19c87cc89eb3024043420784ca081a279c3bf27163322278cf43175513b69aa84eb8f9249ba1cdc39b09d61cb43928bb689d70e6c5c3872117050fe622283d507f1109e26e842689b7287451e82b1145d131e21c8f76894f19ec253444f8ac2510a086c01502190116227804482271afc089441788722dd21d2c49d07490a9e2fd82a6835f105c0d742af839a0aba25ec49519b912e62228fc2823b158408e44b3891232ea258c47f21d512be03f8f86895b53d460a44a78ce62ed200ccc7f0031128e2218fb6828f01fc0a343bb9e7a0eec327448780ce39ca23bc55f1d2111ce5138a290e3628aa230c6bb0dc61a1425d84b90a19043625e810c88bb157c6e8410d821a1382229c1771be205d46f4443380920f5422383f887bb2e9c1ee8ba8883728fc52b91f10e5a29921ffc2df1b550ff652f8a630e3629821fcd16723ae0caa1eec71b17550e6651e8a5f0e46298a0c5c18b07310f665d78b7f175a1c7c5be43d58d7e51021e2c3c50782194a1cdcbab174e1c8c5bd4399a846459c832434387360e641a18f3887a73f8471f43cf8dfe1a121d7c7571c7d0e960278cdb09d610ba1d1c04f248e43cc06a4391a8b20b921c0d4c31d550d163818fec866312249fb84a6863f543c18dc03123850bc626b855285df005c20742eda38601448b38ed10d9631aa058cb8f01610ba613a912a85b305fc5ff42d19f3a393a141c48d05050ae63818c7a854f09a415c40ff88a603fa140c6c90a1909de08d83d1021d0926139937682ef05ec0bb423ba53a2192112c2df05dd087626184c5103d01be80793d680d701bc0358f6884270e445c9420d8eb64762081c74f0ff2040a0e5c32f204107263a787f90945069e2af8e10832b11fc9fe415b898231e206cc5f101b1025e79f80970c9903661349110813b34b40608d9880bf0f1415340239d160ab471a4001804600040d3809d055601fc01c843707e61f8442286b50fee056c10840238002069c03f8437090e0fcc3f088450fee3ba43ee8ef123b2496c31585490a9a4822000c05f034e00e421b809d0556105c06c81cb17b200041f98023032a072410e8c390ace038c1248da90abe020417641c98002027406c8417039606540d3843705562f64124855f20ba1fe43ea8f0f1bbe30d48774195832a027432f841701b2072c06181a70ace084c01c843700020fcc61f80e31b5602041fc4195834e10dcaa1841701b2072c04e803900020fcc61a856701c6369c040845c8047017c0d38039086e027420b80d90396000424383f30ace08346cc865d0392365c23f81950abe4174011831f09f2489c6c580810461083600084370ace189caa18d970cbe366c2af870900462eac5ca84f90b8e3d0ca1e405f80be069c04e841701b2072c000820d044a08ec20d824985562f646f18c3f21dd08ee04e80d9082e072c0d3805f041a10dc00082811b21089604e80d9082e072c1558bd90002030c6c88c050771083621b8001090e19744228de31b9a1fdc2af87dd075e496c08b8567099e135c11d405f813a036420b81cb034e00e421b92d70ff61d1c02f8117090e1fdc3ee925b09ae000410680c3007210dc96b87fb0e8e017c08b90ac841b36442b382d0834f083420b80d9039602740d384330002089469580e11a3a3a8420284c1000211fc2b38d2f244e157c1e98d1e81c3197c13280e0844b00045e2843305562f6478795431d4234b48778d1c834f105c06c81a70395083604e841701b2072c00082ab17b241142b38d25178a080623c8201262d03661068f8501b210cc9dd420d882e019c04e80d9086606c4106808507aa0b7a106c0d90e9e0bc2105d3170ace08062c481b582da41020d3d045013905e60be90ee8207552470840e1851e030c93640d981c20274081825f04ae029420b8067036a069c8ad820b0402))) (q (ReplayFast.packedGroup 6 0x1fc0b682131b4a37246e880db02fe14641f8803f23b247cc3ad85df1ed61de43ea8011028207dc1aa825304ae4a2a109c25d05be2c4458d8ae1070e084c5838eef0e4a2c722dac27507b50e9e1d38dc91d4a419c3a68ee92a2a3e6a1d3d40b02c2147c0c387a7025616d46168451201e0e9a2dac1610ace16c612e857b8b0203f20d5c7bf0ede06aa1f3c3e707c20caa2add2511bbd039e2bd84470256159c183853f0bfa156c07280e68ab7156c29f418d984e02fc0c645ad9c1e3e74722457b8a7e17f42bd80e5000233fc073457b8a7e344c2adcd0f01cd136e74c85610876136c745453f812e0a5226dc17b241910ce8ef8f7124610f7e0008dbc87633d5c8bd42158d7a10b207ed49f010d025e10a809701fa3ad20e5c0291fc235c207ec097042a03f41d883df039639c46ba87571fc2391a1efc3b12952072c1d8848101fa025c10a80011aea3844755825b046a154c84b8eb68763025c10a8dcf042a025c07e81cb07be09741d880d5114612249b3857b0ac239bca248067096610c42cb8cda876303542d683b087bf072c2448097042a0f7c0b694a31b9e000412e8eab2892013c2188cdb21b6165c75b84b305be23a21ffc9c30f110f7e0e580fd012e08541ef8d751b9e391c70893c520cd0f7e2448d751b9e3844833874d1dd246ec7cd403b8f56210c774803a873f309c667431d8ac239c20cfd245033d03f61cf831d073e072c04b821501fa122473885611f46373a07ec0bf1142228c89294a31b9e391c75b91350a3203f21cfd3710396025c10a839e8763065c2298a1485a30b447cd439f873e096c6e78e111d6e44d41d89262873f00049288eaa855f14640bf853e839708547588097809a0abc7118097055e072c000839f0902361c7608bf50aa63b2a1cfc097055e072c6c38de1087200cc87d41cb855e0134711809700020abc0e58e831d82158407b92511d950d5e2b080f6839700048158de11d8244d43a68ee908924944765812b04fa4f648e6912b045605c40e58e58855f0abc1ab8097009a1a0c6a042af855e025c1ab800109020e7c2a986830aa236221cfc6831af90d5e9b882af812e01341578357073e366c04b82af06ae0e7c6978db9074300cc144439f891209747d1937b0ac2357a1abc097009a0abc00083571b72375c6cd856101ee0e7a1abc48904ba021c7d187550e9a158416487ab10863ba40338ca9195a00ec928844e855f0abc04b8489009a0d5c6a0855b1b350d5e1578097009a0d5a1cbc0011b250d5e6cd8001203e38649288e24866f3d249c7831903220f1217bc161204207bc7c6832e855f025c02682f7250e0cdc0b68a090ace096c1ff8a2502fe28541ab837f055e28d407589fa86af3f740fa819f25762bc426d4337a6be006c34180011afa15448e18d8885ef0cdc12d816d02560e841ab8a2515c22a5c5938f7903a20bdc7a2835d81d62d021abc16d074204ac2b3825b000212241ab83c707c20f9c1b6838723f614e413a827d098213242688fc9236210c418383df1fce4104a9c84630866514c6eb4357825605b41d0856704b6000403f81a109120fc47a482f70dd20dec777835707fe14649148865073e375a1abc35716022c7428c92290ca90bde2b3816d1e923de41d0812b04b600042448539098213448d8830108620e5c18382f706ba0d8c79e938f0c720f5c1ff88651bae1694a5a43d796222c342a38b1c8743159c0bf83a107fe2c421d0c00100fe12240bf85451c9e1bbc9288e5a866f04ac2b3940b02c2147c0c387a726be48f42188307066d0d5e5838a7716020ce41d083d721020d5a04bc0971d8d15a66188226812f013470f80970ad230c473f8d8327721d6c3a79067044e37722d6cf9b0b5a042c9af45ad833a33cc57885ac8ad3013404b8e1f1cfe15a49b88ddc8ad3160412d83ef198615a475e45af8bc20cb22d6c3c109b5025e0268e1f0b5e16b42408d8300660fc412d8f07046a10c4a7d90971d92436c2d3849b049639548f985df012d16b60268e1f1b06377412e84f502e205fc2d645af809a40ac6ee8d0d1a22387c83387550e9a1eac4218ee900763b249288ebd007e476487081710b5b3e6c72a45a3a4a23aca07bc0f723bd16860008eaa8b3b126ca48459b8bee0a8c83744af8002371a1cfd2511bc50ad61cf84ae842b166c15a821500023b022cdd54b056a08542cd8de109123a0c2b093668b370ad442085998886133c2b3801f0a9f128c52c42b5a3420ad21cfcf590a9e4732168d30326bd0ad67ad821505a20ad400080a51b7234bc61f8dd7265211043fb8ee9235a133c3ba93b90852366c2518591073d161628f847925cd0ad610a82d10912161415a80668b0b08541688441014a12247d1855d0ac232bc23c91ad099e1dd42b9c4a30b1210a456f42d1842a0b44697825b0002375c61f8c3d088246b49d184cf0eea159c00980171b5615d428c85731bc6126c0f082a10856485c2da851085a3097410a80010b0a35f489a82350eaa3c54225883704ea11e49d184cf262e0b44a29840f0aea38640b8801322ae3b5c7614585842a110412e848920ce1d547d188370aba11e48d684cf0eea004c00f85752386455c3058d190dd2128c29a4215842a3b1a087c11b021d08568d082148ae7125411a800f0ae5085610a8ddd04b6419c3aa8837235a1dd400985750fa2) (q (ReplayFast.packedGroup 6 0x36347f081491b1512fe22084cf235a10a400980150eea11e4244859902920f8477487f707ae12aa250c261034511c626791ad08821dd42b3842908e1085635f8214865305b42b3801f2082413c97c41498a3e059c9f1814924320ef40ce832902221bec2b7842c88e3162c2c984cf08f6007c91991b287ab14f452983d52021119e244840d21aa0dfc23c844303ce157426791ad0eea007c2b9437f86fe10ce61a854e883f042c0ce440da6be00548d643e182ee1c421ebc5610abe36e21e2c44b209610320a6c2f102990f063848294877700046bd43b78002349a1d3cd2b005e34821c6c5930b16005c21482a70d090e1e2198d3c86ff369c7f08db486db164482585211fce0da41ed435d823e1cd21acc0ff067b126c2208fef0cba169c2fa8f3f05d90cde70b83ad1c290cd66fb83ad1bf10c8e24e804f09be02c2188c0011a0a35b217bc49b05ee11147f743079a0a019a17bc65d0b4e126c8e182ed00360a5c1dd8f3f0c9e11d497e42cd800234146e342c3aa923ada159c4ef25c10a763848528847700bca0a8dca825731fc13485f101b20d84129802103fa07fc15493ff06460c441e0876d177e119c37f95210c4503e69f28f6d239902fe7ad806880d717dc0364069817e01ac74480f900023a1c65b806900e207a207cc06b017e3a24034800101f23a1a05fd02b017e04ac228847f0e0605b42b3853b060e06162368018817f02fc0358001047606146de423b817e0004035856702da0614749825f0af502fe03580bf1b7d061607c8068817f05b403585671d320acc05f415f9fea51242458e04817f097c07e406b80d602fc0af406b88a201ac0c280690256159c183807103d208ea13dc47f0ace0584062922d281a43a426891328477114403581850256159c18381cf89420062035d02b00d20eb4035808f039e000492882399b8e3f4c75541cfa4a2159c095806b2056372403483ad011e419c3a68ee90eaa1eac70588e71d4a47640b8845105ee08ec720406b80d6057e2b3812b00d201c40b6877b03ea0f848e88451039e04447b4406ba4a2057c000902b075a01ac11c8dd31c2a392c12c8f9c8473159c0b6815f000240ac2d88d93091a096c6eb81ab0ff2117425542338abe3b020afd25120560eb4119806b02bd08ce12d82591bb1057e1d6902b046637640af8e1a846740ac2b3816d0af636546e88da5021b00fc87081ab0eb501ae2b3816d0bee0eb403480710a3e4d7ca058361002a006c010810d07b60a740358451292e4f5a109c55f0425089612e81a98076021a0c6d1351dd647320c2c66100d103e6928866081cf13ac895403b8eaa00ec3a64069a07e3d6c03440a180023a9a034d02b014206a40348e8b08760004749815d1b82039c2af92511d3e1c240c24069835208946dd825f196e0284034838d1bfa063407c8e871d1a0fcc2f08105294638d2112c15d07e2028407381a9044a363c03f858108a200046de92511b86157c8ef87890daa12f428c825704ea54046cf422582ba028407381a9000208946ff9251203e3812112c55f03a3097c17241a983520284073822503a2372a112c1a90142039c0ae80010466365c6e9848d088e49442af82251bbd08ce05080e703a312249b441a983a206a460e8c1b0142039c11c8d910abe03e46e682330e12549a11cc48d0002371c223855f095649446e6827d0979074605080e704b60742112c27d042712f425541d18912157c25587f903573dac3ea928a8353039c7e980a0828349441cb40a1a056028474c8dbf04be02846df856702da3a2474c82b301f9028681580a0826f147c0a08f9a8143028409b82cd1c3504de05081a904ba05b40d585670256013405f81371c82219c3bd41ab84ba537c70541a9866a365209bc0bf2425028605081371bb206a472882df0eed06a612c8567088e012409580870eaa1d343d58ee905ee05c48e691c31d89057e7ce8e50826f028403f809901ce04dc6148c2d1b920fc424b856702da057c6d2851903561ba405184c903a2376c13e85e1035107460b68567088e012424d90650472078419b84df07cd06ae22380490256096c6d28519245209ec6ed81ef093641942fb83c5271d057e09b8c29088e04ac7cd935f02be0744853415f82da04ac2b381ef0a3e061ca05847126bd04de09580570ace05b409b821303560b0a09bc4470256159c0b680490a3e089437480a3281a11a40af83611f364d7c1ed81d1002a04dc55642258a3e05b42b3825d0256419c13d874d1f323ea40f78ee90bbe05060b883610b6a027a050c0a11bb23ae40a082251ca1050675c8f9b02e247649b1875a8143026409580e702820e9c1618da51b92374406d856702da05fc3bd81f51ef20edc9c7825b04f61ba405184c109a2132419e8c2d18523f9c0508a9701d60c045a040a1807e0fc403f949d23b61f4c7748733083e028219ec12b03ea1ea457083d7163209d4a4e934509f252fc7d742c385be0b0a0e7c12b039e47420afc15f04ba27ec5128a0901d628d41bf856703e909ee13d838707062a5c1ae8ae084f72aec5a48b1b01d60dfc5b641418256039c02b8567074e0504374816d014613040d58da51b9237441f8817f007e47cc8ec85ff097d06ae375825d20ce0b7c3aa8a7716222b843d5872b160e0aec15e81d106da09ec19e8ac9160206ac1ac41418ace) (ReplayFast.packedGroup 6 0xa24172874d1cba3ba483581710a8a152ca4985830d020efc45540c9a34203241d6809b028a3b6411780011d2648c43a787f9091212ac23b8294845f3b641ef40c9828a026c117829d0002032214ecc27045e03fc29984891d3e099614a82f1203508be00084671b7a288c74a422388ba493210fc443093a11e4208840f0b2213340d14145a34205120d1c4431fde128c10f414997fe0a520a2c09b000205140a48bc91bfd05260a483ad00022f247494149979200046de92310e9a1d3c77487f926524d5403393a31c6d051604d81491b1e38140a293a11c0505160008dff04be05140b9c5750ee9052604d803301fe0524144848500cd05260b980ff029105ce00080ff097e36f2064d3a11d25026e0b9902701360324188809b019205cc6b981a31a6e40e46aa85610bc2477c14487f7000e2b640804173813603240b981d7800235b20b9c0c9013634140b981a3a82a35c20b9cd7302e61274027802f0bc23554aa780c31aea351c28c855f053905cea0a8d251ae234dc12f82e502e6097c5f082d51f3a351a0b9ca9f1aa903268d0809b019203fc0b983ad000235e411181d700ce0edc000847924621d34773918b03463522111c1d700ce000469393f31a71075e0bc8001075a065c6938d3904be0e420b9c09b019205cc86a8197800235e20b9c3bb0002288c69340c9aa9603fc19e80ff013605cc0eb822304ca065c69f8d3302b203246a0422388e2075e0cb859908ca34fc6998561070d065e68e819704ca34aa0cbcd2d0bfa416c1d3417381fe026c0b9819703ae088c86a8d8484474354107cd5b0a12361a0ebcd2b178a11048d684cf071a1dd20cbc19721aa2fe40e880850e9a3d949d18d4c83a30b5416f419788e234aa0b9c0ff013605cc0eb844303a215742678775003e15d4251825f0fe63f020b9cd2d0bc2083c2068d21013203342468d1f02e6065c4419486841f03fc2cc41d784be53120cec44308f2350c96794350822135400a9104831f34741d38d2c8137026c0c7819d23421204048816502d6019c00083d2833b34140c7c09b204e026c0c791a1033a0004704419d806640e41a4418f813603fcaa581d72072063c0b28c7d088a48b462580150026486479283bd033a0444a60842d0b4a1bec1b2863914a5063e81c818e83af123481c81d71cde05ec8358ee90fee0b0a0ebc75720721234229906b1dd21fdc8ef8033051208ba0c7c20f1be1026e07f809b031e075c11193bd00020e7c8778067285e340c71f422381fe026c0c781d71db205e4972806683af063c04d81d71a0a0004704848d04461d3c3fc901b0b41088e1d6800124623a9a0ebc18f013603fc0eb833d00ce088c00080671f0a1d3c3fc84892a923862111c03322bd075e1488567099e11e432e931703ae16440b682c6831f026c16680ff031e088c11dc001184a11e498b85890b220c4a111c2232359068e28f81e2831f03fc1ac818f00ce00041d08d92831f0e5c0a3d3a3000230946d180db18be050e0a88b84813703fc165809b0002051c0a18ea900ce00bc0c741438286051c0d18e6f285e2b2c72241a3834600041cf849d040f197c10341a3828e068c736814d1d69068ea768171005e111497084d7159601cc28c8bff1ce1063ea0a8ea6828f00042b380c3073e0fa40b68146828737340a1823b1b5d050e0708142828f07c47ee818f1da246520a1cdcd1b96030c60e856701c6368428c8143086210dc6e392471eaa4b8413a8dcf0b2e135c384855f107d050e28c80811b9a050c6e383f3080618ea0a1c0c31b9a4094923844507d61b2c9c58dcf0e12050a04dc2cb0346026c0a384eb9c1e39bc0bd81592711051e0d18147094337c41b8c48b19b1051e06681a3282a0e8473682610bc2321c645807d2462097c3a68457028a22241728f990d2215e40a3855f014704849db409b8596068c05194151d66383c019848d2462097c3a685ad1dd2147c655809b04ea05c41b840a3a82a068c0518e0d24621d3c3fc81a723bd028e0d180a319be15c472182d587d21282051c0330ace122c2f0944b2462097c90082e508621d543a68f990aea210c77486e9013605c42a586310b2e05b41f480a303de07c495184fd28ae0b542e941a39b22068c1a2c3a11b5d068e6c88dcd183a0fa413081a31b424d5477487f70806477a165c2cb068a13ac29093a100ce000498b85750a523afc761825f02b215944258455284d14a601785091d811486267856708f2112c290840e89d74e8427580670002374c0178dd48a430a3c0618013002e3bf4236846f209e38f429a44eb81fe13aa277c0011ba513ae0618479051e159c2679317089616242c8801f081e4044009801720a614d477e837d86fa53f21a2c46705950996613849d05ae09941a244df8916509a03ad2e1086253ac03a446781fe119624e8c270946493422192e108bb1dd426e85911fcd0b2e165845d0002119c2328a231c2d1196019846501fe1212233c00108ce4e8470a446788ba00cc23293a300024e842b88e4a88bb0e5c214c0330002375414480672746368c9aa8ee90fee477c22e8dd6859703fc23380ff0912137c3ba81490b320b2c66c8df8829316640198441235a004c2678429002a1dd423c8489029205dc16f9158883f3e6c9af828d083d137e07f8479099e46b42208775002a004c21484bf0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x10b42368ada831f09ac0c741e5a04e026a07bc0c9075a079407b8d2d1aba092c69f862d055a353a07bc0b103ca03240f38bc51a42158407b82491a39079e058848b03ca0ab4137856103cd09be9b380c904c7157c6af423184d2063a0f2c0c90bfa03941d681e517fa07a20f2c0c90bfa03940b68231178a0792118c7030462092c218816d01620aac2fe80e5075a09a40c7821503c9092e6138249893a0062118d2d7199a533a0edc55f094d063e2f8801d00a6094c8a1939a819310e406483730fae1fec99340c98462076c1d6818f019236da0c7c489031d08c624582dd03bd086e2f88269093a309c24183050436188ca1a8ecd0dba12ec1e741db80c60964626418f8872076a064c2dd098d02c6102809b00c6008c1f89415031e02c468e8d051a4205ec2b080c91a5a477c3fb8ee9253e08b613a8a68816334842b084890161063e972818e843b09d4a80418fa82a356c80f83071ab902c604c818f1e9a02c2102c09b207207660ec809b00c6008c102821c83d752640f5421d8002349c1528d78842301fc2f0910724dd076604d90390136018c01181d9281e08445e282d484230a945fc82d483b3026c031802301fe34141f8820503b2347c6968d2b01021464917878883b3076410282a51a7a501c6a6420582da11fc381826f0ace14ec32f945483f3157c6c441d981861274027924720920a4c125415f888a10b42d2863905021a120a4c00129a904463ca8d3c81c7158433b40c99a3e34846968d2b010214642b08788818b34cc6ad8d5d00fe1e22058d02d1a55026e04d806317b6008c07f816f018a10c408480c901c630c40698703049212e466d92e10b66138c05840e380c603fc0118401018a026c0848bdb019210c40b784810176159c0f490410cfe19b42d2936104ce3f9c10481ff00260ca486d842d228a139c3308f468193089c04d40c580c6122401180c52902359a062c09b00c6008c1d68373291e35a204dc0631a46026c9728d528137008c0318d23013601346b3838f1a69026e0318bdb01fe00040f48d6280c7018c01184010136122406480e30189032601180630136122414a80c901c605ac2408439080210ec2af92d3241a1fe40bf87d51c76502420240c98046018c04d84890192038e2c081de8193100424482950872370421d855f25a63f9411640c589b6398a04dc09b0912008c21c91b103b2077a058c26b289d026e03180230136122421c83f1207e12a40588d8f00fe00cc11840b1887212a43fc874f03be15d48d884c1075a02140af815104ae4c4ca95409b80c6122400080230872026c6de80b100ce4d5c2b087f9045a095c85740b1875a000474a84890872159c14a847709be46c40a882df0982031204dc06301360354767804f093a40fc766811106ee02c204dcc2701fe07a2031c0c9204e5054064802301fe018c00080e30136374ca178acb1c95038e07f80230192018c04d80e3285e34140a4814d1596395a0a4cacb1cb1038e6828ddf029a378204dc581098d018e0a48067013610e40bc83c900c6000467b856701c60b7c1198f7280c705e41e48dd308d630d42b380e31b4e036c28c80810072377c6198c2f08720fc410885e70bd2378425287090ff21fdc3fd923f0faa00443f8874709b2101420381f9040a155c031821d03020d72108c519010210e41f892088137052403381790872201c04d414982920842125c16d093a309c22f42118872416c9de8e81091212a41788e82829310e4a5040c9a82a008c06481490422131c7f087570b0237b2108c263147237dc21c8f0f0fae1fec24482c925b1052601191ed0192098c01180c9147210e463e801526be01cc0a487430fa6453420280ed18b9052677483e08193008c21c81b1019105162b082c88193008c0a280c9057e36640008d051b2505160118149006610e40a2941504210516019843901fe0afc8b28db7028a019a108d1651b690526a0a80010912008c21c81490496308c60f82108497008c21c80ff0ace05142228de30abe077c5228b952ada0d1a0a4c4390c4e0afc2778567088a3784384855f09da2e5c9068da7077e43420a2c5a70936197422284171fde109c36494a505d90326a0a8d9681370004aa18dd48047008c04d8d61019200b40a240c98192026c0118d610002358c76c809b004603240008d631ac22f6c07f81490a66359a0a4c09b004635a46918a231ac1051600091ad1ac5032604d80230002358c69a8d231ac203fc0648d67028a15842388d52828b12341c594268193026c1c74023813603240008e87028a4ef4064809b028a008c1e58dfd091a126c8e1842309561fdc1258ee9292641aa0a2c0c901360f2c04d80c9028a008c0a48e8b01fe32dc132c49d1eaa11142d292e109ba0bf417d84d1050d052674681491cba08be0a682948293127474680bb1ec23eec03a8e3502e2135c28c8148828b008c04d80c9079605147468dfd1d1609ac65b80ff052a108c2768e3504f614b20a2cdfd00660a2472e816b0ace0a542fe807f1d1a1c242af8661175613b41ff86e127160efc71a851307b5008e04d80c90796008c0a293bd1bf905166dd83ad071e3a2a011c09b01920f2c0118e8d09160992011c09b019e03246fe8dbb079603fc0a28e8b045e3974a178022845f32dc13d85711c6905166fe8e8d0066122c2f0825f2462) (q (ReplayFast.packedGroup 6 0xdc69580030046018c05880371a7a35c489a874d0e9e3b9c3fc93291ab64e8c8898d4c8163018c01b80b10006008c155955d000634dc0018023075a35cc13e8d750abe039c08040b1806e018c9d080031a6e000c01183ad1ae60fec6ba409b82a24972047c4ab23be123469f4063806e000c031808f2a9635c2047c0632a1a00dc0318003075a35cc9e38d55029a35d2031c037049634ac00194dd004500de0318037013601d600180230556099c78b955b1efd00de04d807500063834246808f00c6008c24080370aa6141c759409b80ea018c072800304ce1d5c1f1809b26c239b40e58e42813700b410f407580c6039403a800300460aac13583ad031e120c2f8816f26ee1c0c16d83430b66170c2c6858706c610b408983d480eb018c0728c2704c9018e001802300c6026404d80b100ea30d4072837f0866059c9af819d1f36042c06f91f906d901d60198bc900ea0a242b88e812746395a058c48d01623ba43fb8037095502c604790c9195641c4759409b81ca03b41d680330136373460e8f030ebe205415681e91b42373c6ce8dae81370eb4155809904620b6c81f82ad0b8616cc21684d700ea391404d8eb6812f14645ff407584fa3d3a031c00300c60eb45e4807480c7000c01180e50162018c7108d97091654dc9b34063812e110c970849d184e0394031409781ca02c4001802305563acc0478e0d006e129c04b40b1816203b62218c0d0b1e4e740098017286a085415381288163000c1258e0f1b22312c0f484a080eb023c2cd8e0c80cb16440d140638946088a01bc2ab011e157c04b400380ca000424680370006018c03a945909561fdc77485f70eae3f5c1748d488137146416c40758006470c009936100c7018c03a8065000200dc04d8d2728b2032204dc0750006026c05880648193097417240b1888a024a04dc06500c6123401b875b1dd21d3c3fb9067295d000e03182ab0192026c2b4809b090200dc0018bfd17f6018c03a806502d6159c820825b03561d6c3ab85f91a9e0ba47eb409b806e000c03180751a5a3f4c6c44075806e000c0648d8500ca00046bc85a7091a361c2af84ab0fee3ba404d8d2b00ea019424680c9006e000c6c28d870abe12ac3fb8ee9000235e418d92b4813701942468063019200dca6d407581da120401b80030192361403280011af2126c13a85f705f2414432b85131a9a1c140bf833080c7026c03a822100c501d61028065091a00dc0018d5d000235ec0588d892a921fe43bc918b00e903b62188093893617dc8e185a71de600c495a8275214501d63ab8d4e80cb032403282ab009a00dc03a80031a7e000469c80930862038e86d80c580264d82049c0c900ca0aac0268037247a34f203ac0c9006e0194155804d1a7a34747e98d4080cb00dc04d80ff00c601940a4826d01250196031809b006e000c19f4063816200dc244820500ce000454c403780c6318403186830192018c155804d000210e400183371c42122425487fb0e8e0c7a001c0c5006e0aac064807500ca178402680031a664ca43fc8f6b28d901d603a80c5806e15440324075819200dc155804d000601942f080e309164a3c6988567273213041964065819200dc155804d000634f403283571ab501960648003006e0aac0268d3d04fa159c6c386270abe1c243308b50806f038c3ab80e302de120403285e109160fc403a807f006e1fe47b587d50f6e144c2c091db1fe2454a01bd329006e0814001862701920fc4039851904c6031203ac037040a000c24580c907e234cc0888d3080cb00dc0718003019201943ab8d4c80cb03240018d3d17e62fdc102811d1ab500de0f280e2806b0c8c03a400381c6018c0648683000610e496b87fb0e8e0aac0268bf5292a37da001c439091646c496b87fb0e8e1fe43fb81df17ea1a0c34b84c10ef20aac0268003249637b2001cc5918aa0fc404094b70a3204842f382352a1e01940018037006a130c076811f0cce04ec992813e81c7038c07b80c901fa0aac026818d1a3a0d5c690418d819203f4155804d01c603dc245818d04ba17848338fa30eaa1d343d588431dd210740e7827d0076473415d81ad17a5073e1c98d32831b032407180f7041d03f600080e301ee02c469381cf00cd038e07b8627019210e40318bf525ae0aac00087f901aa013407140f781920764155804d250e03dc0f380fd1a56154468e40fd81fa3e6c0b8818c81fb01f40b0800101920aac026848b07e234f45e38bcb04ba17848338fa31f321d543a6855d108649f407e86d10afa15dc28a84b30a86207c818882b04f2167a0f3c0c903b20aac94380f7009a0fc40f38d2b1a3e0abc68e41e78916079c10d90671f461d543a688431dd23d642a591cc8437079c13e80c91a9a0b7c94241e781920aac02683f11a7a34c42f09067296e1d3207bc00105560134313843917ea4b5c3fc80e38e9e44d42d48d9281930eb406480f707760ab407141cf8a1235f2071c0c901ee00041d6944d1a92073c03380e31af9073e07b80c90002079c5f483ad278e073a0f3c00101ee0324693945905be137a07bc0f70436011c0f3941501a5079e0f383ad01922ff4282421b83ce03241d680f7278e35742fe80e504361d5c2ba8d4f1eee12242b08431096a206a0f3c0f709164a04009816f0e06120c16d903f0aea16cca0b84310856) (ReplayFast.packedGroup 6 0x27c2f087ff108610743f887f90faa3dac1448031000a0fc403f87890a2a145c22880b10b02476c3018693014a1c243178c3b07ee218a058c0070912018c0bd856123be1fdc774809f04ea0fc403f87890a3200045348da2813b050404e40a58c6214ac2ac40978b560a2c11440638126001c001815d0912019c9288db70b02363422483f107ae36e403180730daa12ac03ac257043a12f2031c5190421001e01b8003091201946d780071b764ca400087ff0fee371c42192511b9a018c0588d90800f00dc0328daf0ac2000c0608d9100ea05ec9288dcd0bc2477c14487f7000e3ba4a5b929f045a3682049d0450005023e33486750b2a484203dc25b1b7901d601b84ae80cb000c01b80690196000c01b807b00d100de7ad8002806b059c09b402d87ca5462011c2a706c612b40fe93ff0729003e12f94c31d09000e001800f005a075c001800f005a0754001802d001e00dc01180651a6e00d40648d24806b000c007802d03aa000c016800f0902019469b848d006a126c25587f70bee0be477490511aea144c6a390e102fe00c45ff84d70b3901969de80358006003c0168037004635cc24580351a6e024c0ea808e806b000c016800f1ae6076c6ba402d89120004007802d28b201d2016cbc9006a000c011802d000200dc12e800f00ca2f8c5f383bb035234e2032c003004600b401b825d01ce284c3ba4035812e00040079459006a00b41bc803701ce000c011802d04ba05cc8bb4035812e000400780350ac2355a01ac0a5005a020c0018023055603540738037093a00d491680650ee9039e00781f9012f122403ac003004600dc7d1802d805a003c00091a11a4d00b65e4802d00ea003c68e80030046122401b8d2d012648bc04740938ffe1fdc42180639dd20ad2016c4411db2336c613849d001e00dc0018023055617f40168d2d1786076c29f85b308f2128c6a192cf059e13547f3400f8002025c0498063001e039c5e48d93184200cc0a382891b61039e007809300c6025c0008ed9184208ea007c09300c6025c000800f01ce10a46c940e78126018c00780970006008c01b93170aea039c2f0825b046a4c7c84b8d8d18061662073c09300c6025c0078d99186e12fa007c097012600040738dd5006e178400180230002025c049806304b608d423c844b262e133c2ba840f263e455c007801500ce20c456c94aa81cf024c031844319b612740018023055600dc2fe80e70abe14fc03885b3259e350c26a81a281cf024c03184790886336c2d292e109ae309c24e80970912000c0118037055612ac3ff87f70f561fc47858275248e3f6c1d180d502e2074c0e285550a2614649268537180e13340c840938006000404991a101ce38242448eab0abe12ac3fb8ee926aa0eba073c0e7018b03148e140e7a342000c011803701ce00cc144825b046a425c7378567006e000c01182ab0bfa198475b855f04ce2d1a073c0932342000c0118235034e00dc001802304b6383c8ef86d50ffe15d43d59435057a38442408c4b18920f446f8816f0665024e8d080e70006008c11a803704b6024ca54806681270004001802326521ffc3d580930579039e9de8445234252a497084d700061224073855f0639039e00184ab0ff21ffc3fb8f6b0f1e1eac07387f104ea3f6c0b885590aaa1acc22d85170a2a03b473781db1ce103b60018023006e096c11a8f910c0e181415e86910af20d02073c7ab0006008c7858036805b112c76a85910b124c0423e802d006e000c01182ab0bfa013c24e8c271eaa286c970914b213616cc27484e305c23fa429f84610abe0f7204bc08300c6025c0018023006e0974043874f0ff21d5441b8001262e15d430586050dd211542558c7b0ac2121a04bc0370006008c031844320ce1d5441b825d09123e8c7a7855d04ea11e43ba84cf0aea16242c8801f0c0a182c64f905680c7000c0118001006e018c11c409387a23aaa031c0630006008c01b82ab012e035407380ed01260d146c84093a0ce1d343a78ee90ff251d42188093265237c2076c4eb1b99039e92382751e9e0a8c6e6409780c6000c011803704b60aac04b80cf046a039c6e68d910936169c2468033267a426421882751de65182073c23520ce1d543a687510f563ba43a3934f078e039c7e98e1081cf1234019906b194a0b9204bc04f093a018c00180230556039c6e6859d09ae0a8c7ed83a302e2368404b8dce81cf018c0018023006e51d4218932d1fa63ada031c0370bc2122c001802304b600040318dc720ce3e8c7cc87550f564d3c3958eaa80c700dc2f0848b0006008c12d8063046a425c6c890671f463e643aa87ab269e1cac70840638006018c058c1db1b9d018e01b85e10916189c001802304b617f415590671f463e643aa87ab269e1cac330853e806f00dc0318197000200dc0318003274235b2031c003000200dc0318ea72342018c0018023000200dc6e98ea708f233dc07280b11d7e4c5c2c485912022078c19b8233067502c603180030046000401b8dd304b2021c3a787f90466477a031c003000200dc1d68063016247ac75440b180c600dc8f580030046122c00082ab04d63aac2af85071c120f8c0338fe10a5a38fa031c3ad0006000401b806327423aa2031d3a10006008c00080371b8e122c00093670abe3aaa01bc0b1006e000c6b8954b0162))) (q (ReplayFast.packedGroup 6 0x465f41a7800235ba0d1c00119a106760008cd4832f0004756419180023a920c7c0011d6106360008e6a82ff000470541738002334a0a6c00119ad05260008eae828f00046c0414580023b220a0c0011cc104de0008e7e82470004720411f800237aa08ec0011ca1044e0008e528223000463a410b80023952081c0011a9504060008e4881fb000471c40f780023aea076c0011aed039e0008dd081cb000474840cb800233ba064c0011d7902c60008d82814b00046ac40a18002359204fc00117dd02760008dc8812f00046df4093800230b203dc0011c3901a60008df480cf000462840658002384a031c0011a7501260008d948063000470d400f8002387a003c0011c010016000815102c2369406d817f212a209a001c001017e3982000c0310002000c15580bf001e00141d6844f18e10006002800f075a001c0008525013a001c00283ad001e000403440078006003c0038005075a0ecc6cc403180924b940078007000a17f400180310182411419a4049801e00141d68003009203040324049801e001c00283ad000636648dc8e04801f01241b8800f0006030405f8067093a06bc00386fd00c5003e024848b00f615849b3804900f650bc0028007001e0ab46f3407b800601242458007001e02fc03d814526cd0126001804907660012024c00308a2025c02482150126027624e8062812700141d6800301260aac05f80071b1a4ca43fc8779231604ac6c540978126000c15580bf00ce000400293290ff21de48c582ad1b45024e0018093018202fc6d68001045e36f2049c005000e50546c7407b800e000c05f8dee80d3000c4cb8dd480cb265c6e1406380320012020c355283900c600283ad000602fc732400780624fcc0038041001e00c404c8005075a4ca43fc8779231604ac6d4404180c600c41ab800f0062001c246800307be0124223856102f64ca41e0804080c74fcc01840418ffe1fdc42187f1006b5394052403180ca00c400283ad001e00d4732844f067500d6002903f000a00d401dc5c505b500d600285f100ce000c0248449042a11fc04c808301a212342fe80e528d200d4172855d0e0609a400c952b054e11b42c3884c806b019c002825704b24e6c14a8275006900de0fe80968063001c03280670006111c007848d000a0eb46db8dad04fa00d46dc400fa82a00160188037076a0014001800f02ba00ec0038d96807700ec0019371006e00c4002800306ae156a01dc005000e13ba01bc00300620aac05f8005001e019c0ae8df7089212349288e8104fa00d47414031806e4b9401840378006001401b93711b8100de0188003001e057400280370006281c0d08003001e00146178c3309de01248e18ddf023a369c00280030486111c61a800f02ba039403a4037940e365a01ac213000500c601a8031006e0014001800f02ba06c41218df7194210c407280751d0601cc16f8282806f000c8228030806b00c400180350052031c82280030246019a01ac0050062000c8228db48063001400180bf1cc5003e00280370006003c6e58031055602fc9728e6c806300dc00280311cda158401b8005001e372c018800300ae0c2c2468a0d284d00c6002803700064114745400f806e00140078003055602fc73680011d4e153470683570b45003e0028037000600a474580c702460282002c489000a3364001800500620574007803500ce000c02491c3203e37e201ac03700060a940344031806a00149b98030806b00dc0018031055602fc0338489088e00140078035008612742158597190e322c000825d00ae44d402087551086470c21e8e6f0fca178446384b30c6215fc2bc83f50e1e1d0201ac003055602fc01b93731be100c60028037000600c406080bf00c500c601b800f000a37f424480931be2040c918400f800a003c2468fa30ac2000c002800f0062419c3a68ee90eaa20dc24682ab017e09747ce946d00e6177c01a4031801e12340028fa30ac2001401b8031001e419c00182ab017e322c643803b24a239ba018c00f000a000c15580bf04ba000401b806706d63aaa007c005001e01ec0018031091a494466c8003017e407c732407b8006003c05f8005006e018ea6b8e5c801f003c9f98004801f000c018800500c64944152901f001d01d6534935f1f360a2c1978fa506a5018e002806300ea15841724075a98600dc0498e7080c7097c002403180060014000848d006202fc72f81c9246100c60028031000a0a949f980668063000401b825f0701001600193710009001e9b88002800b000c003815d006202fc00080051b1a363c6c9932924a21fe4a338d98800b001c0188003017e1224031807526520a240bd87f90fee00147b587791dd201ec9288dc328da462c2ef80351b5101ee018800726521fe43ea8581081220043c6878f00020f7c03d8dd7042e03c45a940758006019c9288db680c70fc42f08063265215840bd83570fee3ba456c8581013e367c05886d480c7000c05f85511b5900c60318003000e057402b8031013a16042b0848907e217841d5902d1b2610c4a438d8b0006366c8ef80750da902c612b821c8063000c031803102f6122405892511bc655243fc87f70ef23ba48c5809f045a36a2058c063006200042448dd51bae55243fc87792316340c6d140318006001c244806302f615848ef87f71dd2) (q (ReplayFast.packedGroup 6 0x27c0a3411183d2086c017821c81f703040ea802f028d031e10e80e901cd01ae060814701d203b202ac21501d2121a022c1a7032208d401c805c807b01ac1d68055023a00f4008804503aa15c48d0821a818b098474e40558022133c01e856700aa01ac2259317003e16442c48245050a3e74088405580aa00440b4803c80ab00f402a806b0022079c05f81f926aa1d6c3bc821f0126036c0a1882680ab004402a833d007a01ac02a844b0ace133c43a9317003e079c07385910b120b8a035c03d2746004201fc6e3213500f601f803d00d6029404c857105a201ca01fc03d00d600fc05ec177092e05647c2927b0e9a3b9c000403f807a01ac0bd8497002205648af927b007e1614076406b9eb6004201ec011179200448d08f5b013207a495581f902364ee43ad875d0e8e017411a82bf012d00b61d68196804f0a941ad81b080230eb40138197005a009c01e8011013a15c40918057013201ac0d780cf20ce03ec3a6817104fd01ae008809d0ae2048c029c14d05a9004600880c5032100461f9801126aa1c44a018122802300cc03f875b0eae048c06d91f30022318a01ec02d004e06349dc875b0e9e1de48c58123007a02f47c2809c807b06bc035818e804f009c04c802d00ae014c10d8571023a04b40e49287007a125c4208223018e43940e9412d908206c417b835a80a7009c02980c503a504363ab811c80a700b421a8027007a40e40e4849700a6108408e4053805a10d402987431dd2500c3884053804e00b401e90390e8a072201ec84100ae072c9dc91170eb60d6c21a874f0ef23e148c5821b023a052c17b81c8804f00b4013803d0106015c155928700a6419c3a68ee904ba15c427a90fd02e209d487280fb0202126c2d391c3003a518207dc56702c2147c2c19021030e3cf400d80df141e470c2704053805a009c01e90670e9a3ba412e84f521fa09d40e2403d81f6020c02b94b3007a0a9494381a901ca15c42b3849b0b4e470c22280fd251a006c02981612042062c09683e703e900f6019857122be01cc24382f70281009e016803d23ba059408640118bbe0d5400881f7004d05960a58757018a04049aa875b04b606aa0a5c2ab0132015c069814b152612048c4414b890e01ac064410d8556015c04c8093250e039c10f84972386079400e805100a601ac0f48567018e079c06d8c5f02a20f9c0cf81f0818f159c8e18053003611142d38161204205c40c5906b025a1b2c3ad81f50a221f541a584c11fa21762035c11b02f64ee48b581be807b00f4016806b012e0314072406b80d640e405e8d050123121c080808f81b6054c62f406b9a0a039a01ec02d086a00f41108757044900f60168097086a445c0f484930cba0a4478787d30fb63ba43ee874b03f6165c788864f08c6159c9aa8711229a079c0b8811702c2503416281ee805b00b40d3802d03aa00f401681e1011e419c3a68ee904ba03b41f7912f23b23e74052827502e201ac081408f807a00b40f080ed014200fc8af824b014900f601681f9007a00b4050808f014a0784076825b0eae0434081408f805a00f40f080ed007e02640d080d322a21d6c7b587790faa00040b28481012a095c2c091db0c1613043748308807b00b40f0803d2072029201ec0ed02f60834240877901220002016c1e1007a064401f802d017e06349b8915f013900b60c8802d011e1d9404e408fa08a0632016c0c7005200b201ec08f03c200f405f814b017e06f4001848720ce09743a6912f1dd209d48ec81c58bee05dc28f8296837b3e140ac87530f161d9407282bb0191052e0e98765039500f604781e1007a052c68182de829702640d88431208a121c01f84930486197415580ff010a45643a6817102ee3ba4778827502ce147ca8b8f250296006c010832f1f1e0d7c8cb403d813206c43b281c50fca3e143a9878b0e9a3ba40648211042e056404c8fcf16ee457c0bd8563007a06f40dc83cd06723cea047c1e105864dc407380bf011d0a5e0b3836107b5023e0f4809905a20b4c0f3402d855603fc32e824308a23cb40478523052e00b417342c383c2281c822809901ce07a401f91510eb60afe0f4877923160a040f342bb82f62d4a0f0c2bf24a207540d3822f04660aec39c93830ace10c426081e123863bcc15092171ff6459a15fd251018a07e215dc0a50636457a15ac12b05bd089607e822526a9011602280be855f02fc050429d81b64a9484e87328527147c167428b843a18b408942259eba3c3a05ec165017902460b28090841f0504102820f044a072a144d42126d50a0e31680fc8503107c534427b817e069a13cc757020509be3ab812284cb065c04e819d03460892103ca91040d00de029803684c707f489642399e861c4c3718534813f028404f8239044a0752125c1d5054a069a124c23521fd000600094388477000494e423980022faa119c00117d908c60008ec4845f00045f84229800231da111c0011a0d087e0008c28843b00046ed421b8002376210bc00119d908560008e7c842700046844211800233a2107c001192d08160008c9a83f3000469441e9800236ca0f3c0011b4907960008ddc83bf000468941db8002342a0ecc0011939075e0008c5283ab00046bf41d380023ae20e7c0011d8d072e0008e7a8393000474c41c5800210fa0d7c0011d1106b60008e9a8353) (ReplayFast.packedGroup 6 0x1d4a0a803081231c2424a8563102500de1308263006e0caa03ac005140e01240488159000a090c503804904be02243a68ee7012a02440d081d700ce01d48c5811e812b00145038049086206c4226817e81230014822806880ff044c074810080833c5404e403d87a2079201ac3230a4d00ce0d38ff70245009612e809e8047010c13493dd1c4e04a49cd401182e20102002c02326e2001400883f1004601fc24b803d012a00940a380a50bc2521c13c4025804601fc01e8025042a4ee43ad877923160512012c03300220fc4011807f006a00142f091f3004900d600285e100220fc403f8023092e445c0c39487086209b463e8013006a1d5c0854035a7721d7c40a8761108605ec24b80050ac61c240c1803504ea5404048409580fe0044002803d012a051c05280a102f603e204ac07f007a00cc04a81ad042a046c12493b8812b00cc002801107e217848f98177198203f2008c09900fe008c8d08011031a06bc04a818e8133008c04c91a1140e069a04cc02300fe026488b93b908621d6c43a8779231609ba04cd1a1031901fe011807f025a40e404c412d804601fc096803302ee001401e83f1035606b4a3880fc835740e4011412da05640e4050407f800a05dc011812d2342330415580bf092e001403f81030f8e09ea096c005007a0aac0bb8023025a044c01993550eb61d747b587d50e8e096ca87928b086221d40a441778eae008a04cd1a1035d008e04c81ab0046001401e821d02ee008c04982d48357008c2b38093043e06ac100809c8357008c0f3814b03f200cc002803d2936087204cc005007a008c10e85e1092e07a404c81e723161df43af93b903f23d6c04e83f1290d026601181ab012e026414041ab804607a401e821d012a07920c5cab5157a151c559416588ea17b42f7860d109904ae2f88292812b3a8c13e818a811f009c14a40058046023c10d803d00460874a0a809704fa1264049821f012a159c05f81f90066001483f4095807a008c10e9415025605943af881503ce07a46ce81e4811f023c241803d013250540b7826b0be244f404a93e9002e034c127942105520c9c086c5671562120c836408f84ce043424088410446036c9b080170052075404781cb0ace318c1aa81b50bf2094a047c08f03a9067e2b381b481a3034405f80ce83171d7c40a876110861264384856302f653941014187886a445a028c315064201441fc41658046059404b41838bc2080a095d415007a026409541778046025c05f8cc103f1059613e90c9239a44ac08180bf02ed05163ab8112808b015c0d7811b0089050e13d9045034d027e0448ee324ed009e2b186768047009c04f802301320aac01e8145041e44d43a68ee90256050a0a2c027013e3e143a68ee91d45050e04f8027239a008c0bb409f807a008c10a817b007a008c10a8f850ea61e2c0ac802716a60512013c03d004e008c10a81ad01060264140828a804f008c04f81410046009c0c683f10132505414081cb00e6178486040bda61e13dc0ca409f813e02f4a0a8282817b3e143a68ee9017a027a094c01727ad02f606c827523ed027e013809f035e009c7c2874d1dd205647b291f7045a048a04fcf850eaa20dc04f8f850e9a3ba40e491f704ea18b4534811c813f178498c400b80161d443eb87550f2646a42044027a742009a01bc28d27b5009e013803d00463d6c98b8575006e051c13880a4806f4c5c2ba8479099e008c12f92310eaa1d3441b8ee9006e12642f0906b0c121ba49f18176806f00f49dc8214804f008c0e58f5b099e11e4225840f002a4d7c05e40238342009c01b80230556435418182230771008e01b81430932027c01190830391008e04f8143004e112c01e8033013245a415a80231e06096486940238352008a02dc44b08f2159c98b84cf0aea16242c8801f20ae182201bc143004e05943aa883704be51dc3748c7a804f060c0a1803d013e00cc02b80830132009c06786610a7e00dc7a585710e1203f4531940b0e3100de01e86610a7e142c0e440278316060c1528223004e1d6c3a781d10109009e0c582a50306027c0138571023a058428f8187039e050c384822303420aac18180990362126401e906120d609d40b881d10252160c38983671da200dc56b921700b629f2013c19f0132027c02b8027028612640e4835b04fa3dea0cfc099013e015c013814300663d2ca5980e48317060c0a18499013e020c04c8265029a06bc16a82df024608ec93d4183813e15c40a1940f05be02143a68ee92192505407e4143807a027c0c5803d013e060c11881430ea21f5c0ed821308fe4e8c2b3816121d2503491381490dee130431c8405286a10d407b4183830648c20c5c5710225060e01e874d1dd2027c2b890fd0e22044c13a817100d905961bc8084802300440a441438ace4c3c16f8084825319ac33c8369085d01b61b094bb00d9008e63f82690be2132c0b28023025246cc10481ff0511008e13485f109a61be4153802303fa2cec180409f813e050c0a582b9034d059613485f108f64e6c25682ee813f05940d08627013e0aac1818143208a069c11783b882cb00f404f9045028d050e0a58143054a0754a0a8143855e1004008809f0286052c0c180b08297411405f41438286052c82282ae8297100400881468287100400882ab025b02fc0a3409f817e)))) (q (q (ReplayFast.packedGroup 6 0x8bc119870308fe0114010816f012a0a1a010c47f0e0601149f18103004202840fc817505fd011616d84c100a6133c2ba81a10036016402281f880b3018c237804701563f5a029c22f003101160ac90ba8067309c0654029a342006a010c3ad045e018c0d080f300d5002e00d807500c6046c0148049019a0564a19808500ca1d347738445004202143a887670e9a01f403a806307e2059c4f68a051f6602f4098803106a2160412f89ff00160162014c02902a61d5c04f40298eae01d4031811b013e462c773878702ea06e42b1800e804b462c0ba85630375008604f80db13e9006e05f8021204e098404e801b018a340c2f280dd010e0d5409181710e9a3b9ca0e401b817e0084060818d204e006c2608149005e065c2b680328043006c260818d00a6008404e8757006600a405f4021804209d40d7818d04b2056406c4021835e063412c815901121d443a38083017e008402180448043008423781af031a056405f80b702e2096404487530f1601ba010c1af031a09640ac80890ea61e2c3a887470e9a3b9c3aa87ab106e020c0298149003605340b980bf00ba023c128953904aa09a40108017032e00948ab86910af2011404c80a3014e11b428980b702e24234091819303da4f5a053c0bf059e02a40a7918b0245028e2989219014d0266012807d033a068c05f9247015e06440b883f328de2d4c0514045831a02fc0d380d5248e0112047c1af031a09640ac80890e9a3b9c1aa8361027a048a02ec0bf009e010c02281a680a706bc0c680bf005a096c02981a700ba027406a8087203a1d443a3804480bb17dc8a080be80a706bc05f8625013a00b412d80870ea61e2c0ac808e8037006c04e805d00a606ba02ec18d003602741378023034e03440874053a04e02fa020c09d0037017400d81230a320b7c0cb8053035e035c0c685670046069c8338755106e1d3412e807d017e531c37492770c0e052422c82a3277a064401c829c8037014c0d78023034e006c02081590319010604180bf031201b413a82350081006e02981af00ba065c8338755106e02fc06b818d03124bbc0b08567003614e452086e924ee052202ec0bf00ba063404c86710245026628c80530132008c0d38083010a1d3477381af04d24f4411a8cc904ea010204cc14d02e6054404c405d80a606bc06b8155032a048a029c083029a02fc02e8053031a03a40178191032e03ce24e820680a7017407981970bc202fc06180530246125428c816d05be03e603e808510fe443a079c0e1017d014e02e8053032e15b405f4053810602fc0178053031901760a480dd00b903be2fb951281bb097c016405d8292008c0d380bf00ba046c0c6906302e20624432812280bb05240b980bf00ba05e40c6405d8046069c0a480870ea21d1c06e805d0ece1d340ac807d1a0a06441f980f301b6340c09140dd829200e4682819081af09640d0808300460aac06a81a7017e035c0cb80dd04d20aac7138a19048e0d4408d89f281bb008c11a81a681af008c0d380890ea21d1c0d080830556035405f811b01ae491c0c8803900ba037415880d881bb02fc923819101061d4c3c5874d00fa06840db81c102e23ed40a4854528dd035e04487550f5609d406b40d981121d543d580d7a802063a068c3d1031d001600281d6817f00140bf409f800a047a03dc00500f501a6002806880cf00140334065800a0192031c00500c50126002804880630014018400f800a003a003c005000d008e9b88f5b00ea008c1d6815d013a030405f818d02b23d6c03a80c100460eb40ae81af26e202740cb825d01121d4c3c5808f80ea04640b880c1075a05740d780bf031a01be5a9818e8047023c04f825900ea3d6c047806f013e03440ae816718fe0b6c06b8229255a01bc0b3822900ea3d6c047809f01a2057416d903f04d231fc38182d709e6008c08540d79eb6023c037809f01a205440b3918d01ad008e2e285c108e602ac01140d780ea030405f80850e9a3b9c0ae813907e201f4102821504b201cc16d80db0aea1464082917b0242446c95285e70302130c262907281a30544068874d0dad03460b380a7824601d406080bf2906063204fd3711eb60274013c07502ba087406080bf03d20ab40f38495004e0792037c07526e23d6c037809d02ba024c10f809988fe1c0c16d809594a606cc17e406f811e3d6c03a80c1017e025404c8173031a05340a4812302b2096404f8197004a1ba49af851f14a2005406e806f052d027e13480d924ba029c500409980ea057404a8703032a294c1148018812b4dc403a80c1017e04cc03c809502ba11fc381853d14a6144c04c92e30e9a3b9c381907506aa09a41a182da813301d406080bf03b2006204acf5b01b601d406080bf25fe0632047c07501823d6c0d7815d035a000c24a8195011e03f2014c029132e065a014c14900ea03042a6819109220fcc0a680bf031a010c01482f30172178422882c108c6521ca838163024501be021829f053601ba03cc07905be07a203cc2df02a6079a01ec03d012d01d6002807526e2012203ac00500ea3d6c0bf4075800a01d404180d1012a00c4003825d03ae019c0438755106e1e4c2c0938327ca01ec03c822b047e3b8410c81f70542465c07789f90b8a27ea03cc45100f102560028075017e01a406b82ad0092460408f4075800a) (q (ReplayFast.packedGroup 6 0x25676780048123003c06a408f815e0012043c00f0391020e00781ae80ff003c0d6407b801e06a203ac00f0cc101be007814080d3003c07e406785360012032c2a30009018e00783ec80bf0a7c002405b801e039202ac00f048d010e021800480a702ec002404f83120012025c0a9000901260078096807f12740024037809e001201acff9000900be1ec8027804e1c9c390872d1719009e01387250e562eea013cb890e3a2e2a007c005004e539c002802720b6003c002802701c2001401383e901860aac07f8223051e465411e82411f0602d4057846f009600da007c027055603fc0078063054a00bc22c83f30322097c02d883908ae0232017c00f00c6097c017810101ee1784082402f801e097c01382a5055603fc031808d0eaa20dc01785e1020a016c091402f800a003c031808d0ea21d340608001007201f408980db1a020adc39b83550bbe07dc8c24027804e00bca0a81ca806300d4002402f800a018c0138073001e00bc02a94ed02e2097c432402f800a003c031802700e6097c11b4027800a00bc031802702260eb408e800f277a0404029801b0cba0a6424f8229055603fc7df80ef002e11e4002803f03c500be8c0800e804f00140078083005e018c013811d25c61d343f88031039d009e0028627009203cc0134031892a1c242b19462804f0014313806501d20244064400d82aa0032009c17d0009003e0029027000a019c03181e7004e044428c800f01ce004c02f40278cba00c40134065800a018c03f4027801e039c03181e70a32009c02f8027002700140618093055603fc147844b0ace11e42679317081e16242c88013002e40440598fc106fa14d202fc0050182000404e843500ce086c061806303ce020409a87eb0439009e002800f00ca0a6424f81e901ce123c03181e7055603fc06080011e223efc0778597003a005c0fe80b700be01a40cc9423020e01bc98881fb0862006c013841280df018c0f481e7291a1f7a007c00500ce003c06193bd022101ae0028501056501a618a917e80cf0014070800b03ca0eb400581e900c6079c048821c80cb031c002406395960012024c0490009014e00280c129660002024c03301d2076a018d0270009003e82c80048013078c00240078342158c1e8870903821cc408b86c10a1e144425b84e106421f1438c8b80800b01d4029807b0012001c067800f0e12001403180490ace00c40b6930f05be282a018d2c9268a05b40f84007a82a0016029807b001201240188005017e018c152911f000d0016031847900ce0014105406380c6001c0328281013d01960998064801b003485b406380c600c4156806580a601ec00480690092460404f406380a601ec004804904ba419c3aa883722ae15d49f2808e80a701ac024805300d6012481c800700de02fc1d6803100c601ac0248f0723ba10c4071806480df01ac8d0804880d70eb4018825f010e01bc681806b0e9a027ca418068810f0eb4018825f0106003c0318075000e033c83382350eaa1eac15e83d100d205b404385750b02023e98b80be810f0f1c833874d0fe21d5441b825f19064c2c302860b022e116c395871f03d501be1d6803120ce0234681800680d7001416a80c5013e0d546804001802202942b38063011e051c035806f009a069c23c800103f202840ea825d002202940439227046e040a047c06b00de018c02681a708f200040fc80a103aa097400880a5010e178404792270206055c08a8f92810f01ac0378063009a021a035c06f03aa018c147806b00c6030c670924700c6030c08180ed012a04d40a34095891e0fcc28c800103f201f403180c30bc21fd43c0816d07d202540b8856703e1025628c800121ce07e2047c0110ace0292043c4cf034d01be1178011046611fc05282db0b0e067a000c0010142409c031406b80220292000c063055601ac0d38a2100020292035c00b05560132031c07500c5017652a871d14c5016607280fd07e64f0a023c04f1d9e4b8482494448017002c13992c7002e0a9a005c00b04e64b1c023801700b211bc055824e80b309cc963801500164f1c24183a9204e1c0c0b78047156201641498309261e48641af85ed0e0601ac1ce86ad00ba0c02035c1c300bb0c5c31c4059803208a40d4822f03b209dc0ef400b8012002a013c4c11fed002e1d6807a80130024018800b243a1fb4013400b801200c402c800b000a0432005c07501a601a4790800a80b30024018807502d60f0a029d1a1004d00260048007234240e4013c00b00d1002601380690ace05ac240807500c608d412d85e1234202fc1f885af01ea13040049266804f0aac03a81a101a6089a011c5630e1213c2008c1a1002201d401180b9132e05742a0801a804700440d08053002201d401182ad02b9008e02c801103423d6c00d8079004e004403a81a11eb6008a02cc011034201d41d6815d00a73d6c00d4045a0fa147c1b08f9b1fce0f6c05682928047008c260801b02ba0b7485d4021a176006a008c00100c6008481380fb053207540fc825f2a0a1d347738045020609842fb85e500220942022cacb00c5000601081d500c60684050804d003611e402281f901aa097405883d1099e056483387550e9a1d4c3d58ee70f162d4ca0082bd000205c413a822b0a3e059c9f1946506f6280a022c0210342018c02680288043) (ReplayFast.packedGroup 6 0x534267844b003d002e005851b0992003429b400b8d7a165c0018009000e00040068011009a002c0098019001e05242f08709092a18c441e874f20ce014c04e4019899e413c18683c48027001c0008009009a0bd410981730e12133c5d08b6f01e22c72005c009000e000403784cf0816413c186800b000201bc26786bd07890046004800100e900360008009000e01d4002816f02da015402e8a6314aa298439283891479002e1098023193100260058001009a006c23c80a100260bac004400b80161204029400b80020134005802d0006027412e8065016a0144091400b81421212003c001000e000c005800d026e07940e793a304ba02c408580b500e900368d0800b800201340c74007800a001c00681a10016006c98b85750ad60792005c1a10051001e000804c800b0004026804908f200ac267806d081d00060058019000e159c002806700420044000806b004d00462f88011002e2b140128002804f001c2b38005002240fc01081d900ce01c4034805f0a0600d401385f1075a010c1288fc90c26474a013c0070ace0014008800300160064012c25906aa34041b08072804300ec81f4005800e159c9d0801b0006002c00c8055000a00848728486800b001c2b3847f007e111409580048043001c00580190ace4e8400d855d0006046c7c2815928661d4c064878b28b9001e003802100b6002c00c800300664e84872814c8043001c0ec80110016006400381d9004250cc0194021a742006a003c18508fe009c00380210e0614ea010c00b0032133c024805b0022011c26081510049001e81f807100b211fc01384cf0982002c00c800704ae1c0ca95853b0aea05440b68020800f11fc01384cf0e0614ec003816d0035001e81f800b003201c402c847f059e00fc01384c10e0614ec0a8800301121d4c3c587510fae1d5440183ad1ea6422421880f70192001c0b68486804f11fc3818534804b0b7488d40198032016c02b4019a07e009c07393a1013a10d41d6821d03ca1c24049802f0006009402a8031046a3c043a187dd287600e40258018807300e42e781a4807300e40308375167e15245914031a07e01c41d6809308fe1c4c33c819e804b40fc01380e72742027421a83ad043a0794384802f000600940188117007a4d1496481f2807b293c2e78235143d00c6012903f004e039c9d0809d086a0eb410e81e50e1200bc01c83f325d61d0c3ee943b09ae00c40f3808101b61ccc0fb803d149e27f450785cb039a106a01ec3ad1e7a4e2c0cd4031875a11fca06804f1e86283a012c02f03ca07a401e811b004a158c4fb80bd03cd00be01380e700720794001855d2742159c04e81e9086a00f408d8025200a079c3a4878b037e07040b8809a804f009c017856700a900be2ae903f014e135c0f283ad043a025c04a827502e21c2424a8559102e210c31b8597015d009e81f80a709ae01c401f81e5075a0874049847f005e025c04a850d04ea016404f8293059e165c2dc85a50e1200c4289883f09624a840e38026805f07940498055207e0eb423f803f0a1a01c402c809f0b72169425892a103ba00ba031c30f0632018a037c04d0035015e00881e880ab015c048403780ae0152000c037000101b6226800080d3049c000406788a2000202fc12f0001016e0a58000805700ac000404582ce011202cc46902c900960a98024800b00fc0024047808e000a029c05324e50146027806c8093050c00d404380ce54e201bc04300ed000e01b80570022000a01bc00d009a002c0248001010600dc055805b00724814037856700a2023412b80590fa6056c844405980d2146402d80db001a0134005804905be01f477382b700b204fc2ef909080a30034026803701561d443eb82dd080d00de041806901b60034026800b00920b7c01b809902e20ec4042403781060034026800b00920b7c042800d009a002c024808300d2021c2b38519006e00fc06d82df08fe0eb403f807b07e203fc3a68ee7296e04ec2ef8171059e147428d805f00ce02b4028809f07f2057c2d286cb0c721092043c519001a01340058049232201ba041c00d009a147c041803f05ad020e000800d009a002c02480ab00b64814a07806e801b020c006806f010e4e8c0344087814a021c9d08082814b020c006806f02d2012412f8083014a01fc2f08133092a0414432808d07e605c43aa805b1086026413a8443299a028a052c0a500d202dc02480b500920eb412f8086816f020c006816900dd0296006806f009e0194036400d810611e48d08049099e02e403f80a522d2021c2f08167001a01a2052c479234202dc00880570342133c05c804901224e840ac887f00fe125400880570342021c2f0953b01f201a42898fb30a6e14f409885031e860d340528075073102e605c8048816f46840248479099e02dc05ccf850e9a3b9c8c580690a3e002205bc07f0022046c0d080572342024443d804902b227b48b480870bc2059ca9d8068808f09640f4400f809a065a003c00f000d00160238004806700cc0024045808a001205ac237000901660078058807b003c01e4003801e000a059d4a3000902c6007853e815f0e9400240ad824a0012055c00f021102a600787c4814f3b3400240a5801e0a52051ccdb000902866208004809b0014007804c813f3d5400240999fb6001204bd2470009))) (q (ReplayFast.packedGroup 3 0x5bc02a8a6314c20ff438f86b909fe28f42078385069e02a4031801706de00d4126400d8002002c2b3806f099e002400286e10a1a0efc9648f432716294c1288255003a023c045805480170024000800b0d7608e438c8713099e0c6433c819f00dd002e00580130032006c00680108033028c0008009000e01d40268005099e13240a481910e122ecc5cd8419174a13842738315064a00dc2ed4013800200240038075009a112c037814900361c2427284f909f62eac5d2818b07362edc2a48727166a2ee40e38383163a03ac5b740118022000400480751f82004c28d801880370004026806f00a60102008c001009a) (q (ReplayFast.packedGroup 2 0x240018005090211e4026807500820274037800f029214c412e85e10166048c16f88e902090016000800b0ace01bc8d080070002002c2b3806f099e002403a800500aa282403c851f0a7a000c9af8701002a037c20a80450aea088c0ed8cc30125001e00680010016159c03784cf0012001c03a80050a5e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40953 : (runProg 6 (evenMask 217) (s40953,get4 s40953 0) p40953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h56 h74 h85 h94 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40953 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z884 18),(R Z4753 u8 8),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1712,(R Z6028 u128 128),Z1712,Z1712⟩,⟨Z2771,(R Z7110 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3980 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,Z4925,Z1168,Z1168⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6301,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2943 121),Z7486,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4244,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5134 u56 56),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2267 108),(R Z6617 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u110 (R u94 Z3203 94) 110)⟩,⟨⟨(R u47 Z740 47),Z4532,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u94 Z1538 94),Z5737,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u18 Z2560 18),(R Z6861 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R Z4803 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z6066,Z1788,Z1788⟩,⟨Z2803,Z7170,Z2803,Z2803⟩⟩,⟨⟨Z326,(R (R Z4033 u8 8) u56 56),Z326,Z326⟩,⟨(R u85 Z1189 85),Z4993,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2009 u104 104) u111 111),Z6340,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z2976 121),(R Z7686 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4308,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1388 91),Z5202,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z6716,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3270⟩,⟨⟨Z777,Z4592,Z777,Z777⟩,⟨(R u27 Z1554 27),(R Z5813 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2619 u52 52),Z6922,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1033 116),(R Z4858 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),Z6106,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2840,(R Z7354 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z385,Z4096,Z385,Z385⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨Z2117,Z6482,Z2117,Z2117⟩,⟨Z3052,(R Z7795 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z644,Z4384,Z644,Z644⟩,⟨(R u27 Z1404 27),(R Z5439 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2383 47),(R Z6747 u128 128),(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3341⟩,⟨⟨(R Z803 u8 8),(R Z4657 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5923 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2684 116),Z6979,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3868,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R Z4899 u8 8) u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6233,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7426 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z460 10),Z4160,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1249,(R Z5098 u56 56),Z1249,Z1249⟩,⟨(R Z2222 u111 111),Z6562,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u110 Z701 110),Z4464,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5596,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u47 Z2444 47),Z6819,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3388⟩,⟨⟨Z819,(R Z4716 u56 56),Z819,Z819⟩,⟨(R u94 Z1635 94),Z5992,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u37 Z2703 37),(R Z7035 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u18 Z892 18),(R (R Z4764 u8 8) u56 56),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6040,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R Z2778 u38 38),Z7128,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R Z3991 u8 8),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R Z1174 u21 21),Z4937,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6310,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2947 57),(R Z7644 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4260,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),(R Z5153 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2271 108),(R Z6622 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u47 Z3219 47)⟩,⟨⟨Z752,Z4548,Z752,Z752⟩,⟨(R u94 Z1542 94),Z5750,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2570 116),(R Z6883 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R Z4811 u8 8),Z985,Z985⟩,⟨Z1813,(R Z6070 u104 104),Z1813,Z1813⟩,⟨Z2817,Z7297,Z2817,Z2817⟩⟩,⟨⟨Z335,(R Z4044 u8 8),Z335,Z335⟩,⟨Z1199,Z4999,Z1199,Z1199⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6345 u128 128),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2980 121),Z7739,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z608,Z4328,Z608,Z608⟩,⟨(R u91 Z1392 91),Z5235,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2366 110),(R Z6723 u104 104),(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3277⟩,⟨⟨Z783,(R Z4608 u56 56),Z783,Z783⟩,⟨(R u27 Z1565 27),(R Z5848 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2627 116),Z6930,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),(R Z4863 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1854 116),Z6130,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2850,(R Z7362 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z393,(R Z4108 u56 56),Z393,Z393⟩,⟨Z1236,(R Z5069 u56 56),Z1236,Z1236⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6491 u128 128),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7817 u104 104) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4404,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5504 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2389 47),Z6770,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3355⟩,⟨⟨Z807,Z4668,Z807,Z807⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R u116 Z2688 116),(R Z6993 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3614⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4906,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1892 101),Z6245,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2930 121),Z7444,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4175 u56 56),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1253,Z5108,Z1253,Z1253⟩,⟨(R u108 Z2253 108),(R Z6569 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3158⟩,⟨⟨(R u94 Z711 94),Z4480,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u85 Z1493 85),Z5640,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u57 Z2490 57),Z6827,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3425⟩,⟨⟨Z823,Z4728,Z823,Z823⟩,⟨(R u94 Z1646 94),Z5996,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u37 Z2714 37),Z7058,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3750,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 Z901 18),(R Z4777 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1761,Z6044,Z1761,Z1761⟩,⟨Z2790,(R Z7136 u128 128),Z2790,Z2790⟩⟩,⟨⟨(R Z295 u69 69),(R Z4004 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1178 85),Z4951,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),Z6314,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2951 57),(R Z7652 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4276,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R Z5174 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),(R (R Z6627 u104 104) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3233⟩,⟨⟨Z761,Z4564,Z761,Z761⟩,⟨(R u94 Z1546 94),Z5767,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2581 116),Z6891,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z995,(R Z4828 u8 8),Z995,Z995⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨(R Z2827 u56 56),Z7305,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z348 u69 69),Z4060,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1206,(R Z5025 u56 56),Z1206,Z1206⟩,⟨(R u57 Z2070 57),Z6453,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7747 u104 104) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4348,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1396 27),Z5245,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2373 110),Z6732,(R u110 Z2373 110),(R u110 Z2373 110)⟩,(R Z3289 u56 56)⟩,⟨⟨Z790,Z4624,Z790,Z790⟩,⟨(R u27 Z1572 27),Z5852,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z6937,Z2646,Z2646⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6138 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2855,(R Z7374 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z403 u104 104),Z4124,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1241,Z5076,Z1241,Z1241⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6537 u104 104),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u57 Z3111 57)⟩,⟨⟨Z671,Z4420,Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z5568 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2401 47),(R Z6778 u128 128),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3375⟩,⟨⟨Z811,Z4684,Z811,Z811⟩,⟨Z1626,Z5968,Z1626,Z1626⟩,⟨(R u116 Z2693 116),(R Z7001 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3620⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1137,Z4911,Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z6258,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2934 121),(R Z7452 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4188,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5117,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2259 108),Z6589,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3182 u30 30) u46 46)⟩,⟨⟨Z724,Z4504,Z724,Z724⟩,⟨(R u94 Z1530 94),Z5650,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u121 Z2519 121),Z6845,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3436⟩,⟨⟨Z827,(R Z4735 u8 8),Z827,Z827⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6000 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7072,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z4784 u8 8),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1773,Z6056,Z1773,Z1773⟩,⟨Z2797,(R Z7144 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z300,(R Z4020 u8 8),Z300,Z300⟩,⟨Z1184,Z4965,Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R Z6318 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2955 57),(R Z7664 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4292,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1383 91),(R Z5187 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R Z6710 u128 128),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z773 u111 111),(R Z4576 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u94 Z1550 94),Z5778,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2606,Z6899,Z2606,Z2606⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z4849 u8 8),Z1006,Z1006⟩,⟨Z1831,Z6096,Z1831,Z1831⟩,⟨Z2832,(R Z7335 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z380,Z4076,Z380,Z380⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5051 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),Z6458,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7773 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z639,Z4364,Z639,Z639⟩,⟨(R u27 Z1400 27),Z5340,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2378 110),Z6739,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3322⟩,⟨⟨(R Z799 u8 8),Z4644,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),(R Z5871 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2678 116),(R Z6945 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3579⟩⟩,⟨⟨⟨Z151,Z3862,Z151,Z151⟩,⟨(R u18 Z1107 18),(R Z4887 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1883 37),Z6159,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2886 116),(R Z7396 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4140,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1245,Z5090,Z1245,Z1245⟩,⟨(R u47 Z2188 47),Z6557,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z682 10),Z4444,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5591,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u47 Z2407 47),(R Z6785 u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3382⟩,⟨⟨Z815,Z4700,Z815,Z815⟩,⟨(R Z1630 u30 30),Z5982,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u116 Z2697 116),(R Z7013 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3639⟩⟩,⟨⟨⟨Z192,(R Z3894 u8 8),Z192,Z192⟩,⟨Z1155,Z4918,Z1155,Z1155⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6282,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2939 121),(R Z7460 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5124,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2263 108),Z6594,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u47 Z731 47),Z4516,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u94 Z1534 94),Z5716,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u18 Z2548 18),Z6853,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3443⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4745 u8 8),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6020,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7080,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z885 18),(R Z4754 u8 8),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1726,Z6030,Z1726,Z1726⟩,⟨(R (R Z2774 u38 38) u56 56),Z7115,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z247,(R Z3983 u8 8),Z247,Z247⟩,⟨(R Z1169 u21 21),Z4930,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1941 101),Z6302,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2944 121),(R Z7487 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4248,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5135,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),(R Z6618 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u110 (R u94 Z3204 94) 110)⟩,⟨⟨(R u47 Z742 47),Z4536,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 Z1539 94),(R Z5747 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u18 Z2561 18),(R (R Z6862 u104 104) u128 128),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R Z4807 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,Z6067,Z1791,Z1791⟩,⟨Z2804,(R Z7171 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z331,(R (R Z4035 u8 8) u56 56),Z331,Z331⟩,⟨(R u85 Z1190 85),Z4994,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2016,Z6341,Z2016,Z2016⟩,⟨(R u121 Z2977 121),(R Z7687 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z596,Z4312,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5207,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z6719,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3271⟩,⟨⟨Z778,Z4596,Z778,Z778⟩,⟨(R u27 Z1558 27),Z5829,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2621 116),Z6923,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1034 116),(R Z4859 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6110,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2841,Z7359,Z2841,Z2841⟩⟩,⟨⟨Z387,Z4100,Z387,Z387⟩,⟨Z1233,Z5061,Z1233,Z1233⟩,⟨(R u10 Z2126 10),Z6486,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R Z3074 u52 52),(R Z7796 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z647,Z4388,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5466,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2385 47),Z6764,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3351⟩,⟨⟨Z804,(R Z4659 u56 56),Z804,Z804⟩,⟨(R u91 Z1597 91),Z5954,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2685 116),Z6980,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3595⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3873,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u85 Z1124 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),Z6234,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2915 57),Z7431,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z462 10),Z4164,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1250,Z5101,Z1250,Z1250⟩,⟨(R u108 Z2250 108),Z6564,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u94 Z705 94),Z4468,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5598,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u47 Z2445 47),Z6820,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3390⟩,⟨⟨Z820,(R Z4719 u56 56),Z820,Z820⟩,⟨Z1640,Z5993,Z1640,Z1640⟩,⟨(R u37 Z2706 37),(R Z7036 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z894 18),(R Z4767 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1755,Z6041,Z1755,Z1755⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7129 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z287,(R Z3992 u8 8),Z287,Z287⟩,⟨(R u85 Z1175 85),Z4940,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1961 37),Z6311,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2948 57),Z7649,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4264,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z5156,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2272 108),(R Z6624 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3220⟩,⟨⟨Z753,Z4552,Z753,Z753⟩,⟨(R u94 Z1543 94),Z5751,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2573,Z6885,Z2573,Z2573⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z4812 u8 8),Z989,Z989⟩,⟨Z1814,(R Z6071 u104 104),Z1814,Z1814⟩,⟨Z2819,Z7298,Z2819,Z2819⟩⟩,⟨⟨Z336,(R Z4047 u8 8),Z336,Z336⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6346 u128 128),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R Z7740 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4332,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),Z5240,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2367 110),Z6728,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3280⟩,⟨⟨Z784,Z4612,Z784,Z784⟩,⟨(R u27 Z1566 27),(R Z5849 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2630 116),(R Z6931 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1077 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6132,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2852,Z7367,Z2852,Z2852⟩⟩,⟨⟨Z396,Z4112,Z396,Z396⟩,⟨Z1237,Z5073,Z1237,Z1237⟩,⟨(R u108 Z2145 108),(R Z6492 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7852 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4408 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),Z5518,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2392 47),(R Z6771 u104 104),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3359⟩,⟨⟨Z808,Z4672,Z808,Z808⟩,⟨Z1615,Z5959,Z1615,Z1615⟩,⟨(R u116 Z2690 116),Z6998,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3615⟩⟩,⟨⟨⟨Z184,Z3877,Z184,Z184⟩,⟨(R u85 Z1131 85),Z4907,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1894 101),Z6246,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R Z7445 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4176 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨(R u108 Z2254 108),(R Z6570 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3160⟩,⟨⟨(R u110 Z712 110),Z4488,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u94 Z1527 94),Z5644,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u57 Z2499 57),(R Z6828 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3432⟩,⟨⟨Z824,Z4732,Z824,Z824⟩,⟨Z1649,(R Z5997 u104 104),Z1649,Z1649⟩,⟨(R u101 Z2729 101),(R Z7060 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R Z904 u2 2) 18),(R Z4778 u8 8),(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1762,Z6053,Z1762,Z1762⟩,⟨Z2792,(R Z7137 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z296 u69 69),(R Z4008 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1180,Z4956,Z1180,Z1180⟩,⟨(R u37 Z1971 37),Z6315,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2952 57),Z7657,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4280,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5178,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z6628 u104 104) u128 128),Z2276,Z2276⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z764,Z4568,Z764,Z764⟩,⟨(R u94 Z1547 94),Z5768,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2584,Z6892,Z2584,Z2584⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1000 18),(R Z4831 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1819,Z6091,Z1819,Z1819⟩,⟨(R Z2829 u56 56),(R Z7306 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1212,(R Z5032 u56 56),Z1212,Z1212⟩,⟨(R u57 Z2083 57),Z6454,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7766,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨(R u27 Z1397 27),Z5276,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2374 110),Z6733,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3317⟩,⟨⟨Z793,Z4628,Z793,Z793⟩,⟨(R u91 Z1580 91),(R Z5865 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2674 116),(R Z6938 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4882 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R Z6140 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2856,(R Z7375 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z404 u104 104),Z4128,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1242,Z5078,Z1242,Z1242⟩,⟨(R u108 Z2157 108),(R Z6538 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z672 10),Z4428,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1446,Z5574,Z1446,Z1446⟩,⟨(R u47 Z2403 47),Z6781,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3376⟩,⟨⟨Z812,Z4688,Z812,Z812⟩,⟨(R Z1627 u30 30),Z5969,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2694 116),Z7006,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3632⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,⟨(R u94 Z1141 94),Z4914,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1899 101),Z6260,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2935 121),(R Z7453 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4192,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5120,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2260 108),Z6590,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z726,Z4508,Z726,Z726⟩,⟨(R u94 Z1531 94),Z5671,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2537,Z6846,Z2537,Z2537⟩,Z3437⟩,⟨⟨Z828,(R Z4736 u8 8),Z828,Z828⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6017,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),Z7073,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z4789 u8 8),Z936,Z936⟩,⟨Z1775,Z6062,Z1775,Z1775⟩,⟨Z2800,(R Z7149 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z322 u8 8),(R Z4024 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1186 85),Z4979,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1996 101),(R Z6319 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2973 121),(R Z7665 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4296,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),(R Z5188 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6712 u128 128),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3265⟩,⟨⟨(R Z774 u111 111),Z4580,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u94 Z1551 94),(R Z5785 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2613,(R Z6900 u128 128),Z2613,Z2613⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u52 52),(R Z4852 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6097 u128 128),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2834,Z7340,Z2834,Z2834⟩⟩,⟨⟨Z381,Z4080,Z381,Z381⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5052 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),Z6460,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z640,Z4368,Z640,Z640⟩,⟨(R u27 Z1401 27),(R Z5378 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2379 110),(R Z6740 u104 104),(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3327⟩,⟨⟨Z800,Z4648,Z800,Z800⟩,⟨(R u91 Z1590 91),Z5872,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2679 116),Z6972,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u18 Z1108 18),(R Z4888 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1885 37),Z6160,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,(R Z7397 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4148,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1246,Z5091,Z1246,Z1246⟩,⟨(R Z2194 u44 44),Z6558,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4448,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z5592,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2408 47),Z6790,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3384⟩,⟨⟨Z816,Z4704,Z816,Z816⟩,⟨Z1631,Z5984,Z1631,Z1631⟩,⟨(R u116 Z2698 116),(R Z7014 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3641⟩⟩,⟨⟨⟨Z193,(R Z3975 u8 8),Z193,Z193⟩,⟨Z1156,Z4919,Z1156,Z1156⟩,⟨(R u101 Z1937 101),Z6284,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2940 121),(R Z7465 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4228,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2264 108),Z6596,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u110 (R u94 Z3194 94) 110)⟩,⟨⟨(R u47 Z733 47),Z4520,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u94 Z1535 94),(R Z5734 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u18 Z2551 18),Z6854,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3445⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R (R Z4747 u8 8) u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6022,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7081 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z887 18),(R Z4758 u8 8),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6032,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7116,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z3984 u8 8),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z4934,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1958,Z6303,Z1958,Z1958⟩,⟨(R u121 Z2945 121),(R Z7488 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z534,Z4252,Z534,Z534⟩,⟨(R u27 Z1364 27),Z5136,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2269 108),(R Z6619 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3211⟩,⟨⟨(R u47 Z744 47),(R Z4540 u56 56),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u94 Z1540 94),(R Z5748 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2562 u52 52),Z6881,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R (R Z4809 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨Z2805,(R Z7172 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z332,(R (R Z4036 u8 8) u56 56),Z332,Z332⟩,⟨Z1193,Z4995,Z1193,Z1193⟩,⟨(R (R Z2032 u38 38) u56 56),Z6342,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2978 121),(R Z7733 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4316,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1390 91),Z5215,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2356 110),Z6721,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3274⟩,⟨⟨Z780,Z4600,Z780,Z780⟩,⟨(R u27 Z1559 27),(R Z5834 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2623 116),(R Z6924 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1035 116),(R Z4861 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6112,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2842,Z7360,Z2842,Z2842⟩⟩,⟨⟨Z390,(R Z4105 u56 56),Z390,Z390⟩,⟨Z1234,Z5066,Z1234,Z1234⟩,⟨(R u10 Z2137 10),(R Z6489 u128 128),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7815 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z656,Z4396,Z656,Z656⟩,⟨(R u91 Z1422 91),Z5472,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2386 47),Z6767,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3352⟩,⟨⟨Z805,(R Z4660 u56 56),Z805,Z805⟩,⟨(R u91 Z1598 91),Z5956,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2686 116),(R Z6981 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3874,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u85 Z1125 85),(R Z4902 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1890 101),Z6235,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2916 57),Z7432,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z463 10),Z4168,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1251,Z5102,Z1251,Z1251⟩,⟨(R u108 Z2251 108),(R Z6566 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u110 Z706 110),Z4472,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u94 Z1483 94),Z5616,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2455,(R Z6821 u104 104),Z2455,Z2455⟩,Z3412⟩,⟨⟨Z821,(R Z4720 u56 56),Z821,Z821⟩,⟨(R u94 Z1643 94),Z5994,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 Z2708 37),Z7053,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z896 18),(R Z4774 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1759,Z6042,Z1759,Z1759⟩,⟨Z2781,Z7134,Z2781,Z2781⟩⟩,⟨⟨Z289,(R Z3996 u8 8),Z289,Z289⟩,⟨(R u85 Z1176 85),Z4946,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1962 37),Z6312,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2949 57),Z7650,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4268,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z5168 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R Z6625 u104 104) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u47 Z3221 47)⟩,⟨⟨Z755,Z4556,Z755,Z755⟩,⟨(R u94 Z1544 94),Z5752,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2578 116),Z6886,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z990 18),(R Z4816 u8 8),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1815,(R Z6072 u104 104),Z1815,Z1815⟩,⟨Z2821,(R Z7299 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z346,(R Z4048 u8 8),Z346,Z346⟩,⟨Z1202,(R Z5017 u56 56),Z1202,Z1202⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6347 u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2982 121),(R Z7745 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4336,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨(R u110 Z2368 110),Z6729,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3283⟩,⟨⟨Z787,Z4616,Z787,Z787⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z6934,Z2632,Z2632⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4865 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1859 108),Z6134,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2853,Z7368,Z2853,Z2853⟩⟩,⟨⟨(R Z401 u104 104),Z4116,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1238,Z5074,Z1238,Z1238⟩,⟨(R u110 Z2148 110),Z6534,(R u110 Z2148 110),(R u110 Z2148 110)⟩,Z3105⟩,⟨⟨(R Z669 u69 69),Z4412,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),Z5529,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2395 47),Z6776,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3372⟩,⟨⟨Z809,Z4676,Z809,Z809⟩,⟨Z1616,Z5960,Z1616,Z1616⟩,⟨(R u116 Z2691 116),Z6999,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3616⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,⟨(R u94 Z1135 94),Z4908,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1895 101),Z6254,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),Z7450,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4180,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5112,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6571 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u110 (R u94 Z713 94) 110),Z4492,(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u94 Z1528 94),(R Z5648 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2511,Z6839,Z2511,Z2511⟩,Z3433⟩,⟨⟨Z825,(R Z4733 u8 8),Z825,Z825⟩,⟨(R Z1657 u128 128),(R Z5998 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 Z2732 101),Z7065,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R Z906 u2 2) 18),(R (R Z4780 u8 8) u56 56),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨Z2794,Z7142,Z2794,Z2794⟩⟩,⟨⟨(R Z297 u69 69),(R Z4012 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1182,Z4960,Z1182,Z1182⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6316,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2953 57),Z7658,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,Z4284,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5181,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6702,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R Z3259 u128 128)⟩,⟨⟨Z771,Z4572,Z771,Z771⟩,⟨(R u94 Z1548 94),(R Z5770 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2592 u82 82),(R Z6893 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1001 18),(R (R Z4834 u8 8) u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨(R Z2830 u56 56),Z7333,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z350 u69 69),Z4068,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1222 u8 8),(R Z5038 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2086,Z6455,Z2086,Z2086⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7767 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z619,(R Z4356 u56 56),Z619,Z619⟩,⟨(R u27 Z1398 27),(R Z5309 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2376 110),Z6736,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3319⟩,⟨⟨Z796,(R Z4636 u56 56),Z796,Z796⟩,⟨(R u91 Z1584 91),(R Z5869 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2675 116),Z6943,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3577⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6157,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2857,(R (R Z7376 u104 104) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z405 u104 104),Z4132,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1243,Z5083,Z1243,Z1243⟩,⟨(R u110 Z2160 110),(R Z6539 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u57 Z3116 57)⟩,⟨⟨Z673,Z4432,Z673,Z673⟩,⟨Z1447,Z5588,Z1447,Z1447⟩,⟨(R u47 Z2404 47),Z6783,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3378⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨(R Z1628 u30 30),Z5970,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u116 Z2695 116),Z7007,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3633⟩⟩,⟨⟨⟨Z190,Z3886,Z190,Z190⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R u101 Z1901 101),(R Z6262 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),Z7458,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4212,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5121,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),Z6591,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R (R Z3184 u30 30) u46 46)⟩,⟨⟨(R u47 Z728 47),Z4512,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u94 Z1532 94),Z5710,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2541,(R Z6847 u128 128),Z2541,Z2541⟩,Z3439⟩,⟨⟨Z829,(R Z4741 u8 8),Z829,Z829⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6018,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7074 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R (R Z4795 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z6064,Z1786,Z1786⟩,⟨Z2801,(R Z7150 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u8 8),(R Z4028 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1187 85),Z4981,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1997 101),(R Z6320 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2974 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4300 u56 56),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1385 91),(R Z5189 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6713,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3267⟩,⟨⟨(R Z775 u111 111),Z4584,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u94 Z1552 94),Z5787,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2616 u52 52),Z6917,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1022 116),(R (R Z4855 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6098 u128 128),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2837,(R Z7342 u128 128),Z2837,Z2837⟩⟩,⟨⟨Z382,Z4084,Z382,Z382⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5053 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),(R Z6462 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7775 u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z642,Z4372,Z642,Z642⟩,⟨(R u27 Z1402 27),Z5381,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2380 110),Z6745,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3337⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),Z5879,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2680 116),Z6973,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3864,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1111,(R (R Z4890 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u37 Z1886 37),Z6162,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u116 Z2892 116),Z7424,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1247,Z5093,Z1247,Z1247⟩,⟨(R u108 Z2198 108),Z6559,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z699,(R Z4456 u56 56),Z699,Z699⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5593,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2435,Z6791,Z2435,Z2435⟩,Z3385⟩,⟨⟨Z817,Z4708,Z817,Z817⟩,⟨(R Z1632 u30 30),Z5989,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u116 Z2699 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3976 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z4920,Z1158,Z1158⟩,⟨(R u101 Z1938 101),Z6286,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2941 121),(R Z7466 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R Z6598 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u47 Z734 47),Z4524,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u94 Z1536 94),Z5735,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2558,(R Z6855 u128 128),Z2558,Z2558⟩,Z3446⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4750 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6024,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,Z7108,Z2753,Z2753⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z890 18),(R Z4762 u8 8),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6038,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7117 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1173,Z4935,Z1173,Z1173⟩,⟨(R u37 Z1959 37),Z6309,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2946,Z7643,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4256,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),(R Z5144 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2270 108),(R Z6620 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u47 Z3214 47)⟩,⟨⟨Z751,Z4544,Z751,Z751⟩,⟨(R u94 Z1541 94),(R Z5749 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2568 116),(R Z6882 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3469⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z980 91),(R Z4810 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1812,(R Z6069 u104 104),Z1812,Z1812⟩,⟨Z2806,Z7295,Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4040 u8 8),Z334,Z334⟩,⟨Z1194,Z4996,Z1194,Z1194⟩,⟨(R (R Z2033 u8 8) u38 38),Z6343,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7738,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4320,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1391 91),(R Z5218 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2362 110),Z6722,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3276⟩,⟨⟨Z781,Z4604,Z781,Z781⟩,⟨(R u27 Z1564 27),(R Z5847 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2626 116),Z6929,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u82 82),(R Z4862 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u108 Z1853 108),Z6122,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2847,(R Z7361 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z391,(R Z4107 u56 56),Z391,Z391⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6490 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7816 u104 104) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4400,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5490 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2388 47),Z6769,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3353⟩,⟨⟨Z806,Z4664,Z806,Z806⟩,⟨Z1606,Z5957,Z1606,Z1606⟩,⟨(R u116 Z2687 116),Z6992,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4904,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1891 101),Z6236,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),(R Z7433 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z466 10),Z4172,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1252,Z5103,Z1252,Z1252⟩,⟨(R u108 Z2252 108),(R Z6568 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3155⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4476,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u85 Z1487 85),Z5636,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6826,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3415⟩,⟨⟨Z822,Z4724,Z822,Z822⟩,⟨(R u94 Z1644 94),Z5995,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u37 Z2712 37),Z7056,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z898 18),(R Z4776 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1760,Z6043,Z1760,Z1760⟩,⟨Z2788,Z7135,Z2788,Z2788⟩⟩,⟨⟨(R Z294 u69 69),(R Z4000 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1177 85),(R Z4948 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6313,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2950 57),(R Z7651 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5173,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u47 Z3225 47)⟩,⟨⟨Z758,Z4560,Z758,Z758⟩,⟨(R u94 Z1545 94),(R Z5764 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2579 116),Z6889,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3792,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z992 18),(R (R Z4822 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1817,Z6089,Z1817,Z1817⟩,⟨Z2824,Z7304,Z2824,Z2824⟩⟩,⟨⟨(R Z347 u69 69),Z4052,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1203,Z5020,Z1203,Z1203⟩,⟨(R u57 Z2067 57),(R Z6348 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2998,(R Z7746 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z611 108),Z4344,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),Z5244,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2371 110),(R Z6730 u128 128),(R u110 Z2371 110),(R u110 Z2371 110)⟩,(R Z3288 u56 56)⟩,⟨⟨Z789,Z4620,Z789,Z789⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z6936,Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4867 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 Z1860 116),Z6136,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,(R Z7369 u128 128),Z2854,Z2854⟩⟩,⟨⟨(R Z402 u104 104),Z4120,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1240,Z5075,Z1240,Z1240⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6536,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z670 u69 69),Z4416,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),Z5550,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2398 47),Z6777,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3373⟩,⟨⟨Z810,(R Z4680 u56 56),Z810,Z810⟩,⟨Z1624,Z5966,Z1624,Z1624⟩,⟨(R u116 Z2692 116),(R Z7000 u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3619⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,⟨(R u94 Z1136 94),Z4909,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1896 101),Z6256,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),Z7451,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4184,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5115,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),(R Z6572 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4500 u56 56),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u94 Z1529 94),(R Z5649 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u121 Z2516 121),(R Z6840 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩,⟨⟨Z826,(R Z4734 u8 8),Z826,Z826⟩,⟨Z1659,(R Z5999 u104 104),Z1659,Z1659⟩,⟨(R u101 Z2734 101),Z7070,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 (R Z908 u2 2) 18),(R Z4783 u8 8),(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1765,Z6055,Z1765,Z1765⟩,⟨Z2795,Z7143,Z2795,Z2795⟩⟩,⟨⟨(R Z298 u69 69),(R Z4016 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1183,(R Z4962 u56 56),Z1183,Z1183⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6317 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2954 57),(R Z7659 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5184,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6704,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z772 u111 111),(R Z4573 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u94 Z1549 94),Z5773,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2594,Z6898,Z2594,Z2594⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1003 18),(R Z4842 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨(R Z2831 u56 56),Z7334,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z4072,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1223 u56 56),Z5040,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2093 121),Z6456,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7768 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨(R u27 Z1399 27),(R Z5323 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2377 110),Z6738,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3321⟩,⟨⟨(R Z798 u8 8),Z4640,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),(R Z5870 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2677 116),Z6944,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1095,(R Z4886 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z6158,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2858,Z7395,Z2858,Z2858⟩⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,⟨Z1244,Z5087,Z1244,Z1244⟩,⟨Z2170,(R Z6540 u104 104),Z2170,Z2170⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z676 10),Z4436,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5589,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u47 Z2406 47),Z6784,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3380⟩,⟨⟨Z814,(R Z4696 u56 56),Z814,Z814⟩,⟨(R Z1629 u30 30),Z5972,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2696 116),(R Z7008 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3635⟩⟩,⟨⟨⟨Z191,Z3891,Z191,Z191⟩,⟨Z1154,(R Z4917 u56 56),Z1154,Z1154⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6264 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2938 121),Z7459,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4220,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5122,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2262 108),Z6592,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u110 Z3192 110)⟩,⟨⟨Z729,Z4515,Z729,Z729⟩,⟨(R u94 Z1533 94),Z5711,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2547,(R Z6848 u104 104),Z2547,Z2547⟩,Z3441⟩,⟨⟨Z830,(R Z4744 u8 8),Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6019,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7079,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),(R Z4798 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z6065,Z1787,Z1787⟩,⟨Z2802,(R (R Z7151 u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z324 u8 8),(R Z4032 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1188 85),Z4990,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2000 101),Z6338,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2975 121),Z7685,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4304,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1387 91),Z5190,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6715,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3268⟩,⟨⟨(R Z776 u111 111),Z4588,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨(R Z2618 u52 52),Z6920,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1025 116),(R Z4856 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6100 u128 128),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2839,Z7353,Z2839,Z2839⟩⟩,⟨⟨Z384,Z4088,Z384,Z384⟩,⟨Z1230,Z5054,Z1230,Z1230⟩,⟨Z2112,(R Z6464 u104 104),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7794,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z643,Z4380,Z643,Z643⟩,⟨(R u27 Z1403 27),Z5402,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2381 110),Z6746,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3339⟩,⟨⟨(R Z802 u8 8),Z4656,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),Z5906,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2682 116),(R Z6974 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3866,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u18 Z1114 18),(R (R Z4898 u8 8) u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1887 37),(R Z6166 u128 128),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u116 Z2898 116),Z7425,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1248,Z5095,Z1248,Z1248⟩,⟨(R u108 Z2205 108),Z6560,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u94 Z700 94),Z4460,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1476 94),Z5595,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u47 Z2443 47),(R Z6792 u128 128),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3386⟩,⟨⟨Z818,(R Z4712 u56 56),Z818,Z818⟩,⟨(R u94 Z1634 94),Z5990,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3979 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6290 u128 128),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2942 121),(R (R Z7467 u104 104) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4240 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u18 (R u10 Z1321 10) 18),Z5133,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u108 Z2266 108),(R Z6600 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u47 Z739 47),Z4528,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 Z1537 94),Z5736,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u18 Z2559 18),(R Z6860 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3447⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6026 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z7109,Z2758,Z2758⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40953 ok40953)
