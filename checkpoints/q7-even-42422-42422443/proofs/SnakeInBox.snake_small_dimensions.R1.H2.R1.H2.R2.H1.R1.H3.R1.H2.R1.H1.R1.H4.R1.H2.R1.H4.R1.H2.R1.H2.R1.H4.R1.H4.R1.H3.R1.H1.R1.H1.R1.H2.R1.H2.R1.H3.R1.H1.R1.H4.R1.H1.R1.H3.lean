import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 9150395792063801491480) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821735768159698950) (lf 12013699092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007723) (lf 8781587017975575740452) (lf 1007723) (lf 1007723))) (node (node (lf 9740205143286557491204) (lf 1135014318682636312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 7379454321087469649950) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 9127067656) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 1071986462277091436) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980732527781374738436) (lf 139651064365182) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 1144013272942362676) (lf 4362543157) (lf 4362543157)) (node (lf 14430052505) (lf 6936669404126758780942) (lf 14430052505) (lf 14430052505)) (lf 115457138711704186634747966)) (node (node (lf 8043618171440365453450) (lf 1144024269602144328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 8265006138411358617658) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 999880489727410196) (lf 15772475619) (lf 15772475619)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 7084261378811794538524) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 16577232932) (lf 13490512069) (lf 13490512069)) (node (lf 139104127393965) (lf 12617515068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147336437276676) (lf 963856091493089308) (lf 147336437276676) (lf 147336437276676)) (node (lf 385065) (lf 7896071241543333707806) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 8707800026287440527368) (lf 1712209) (lf 1712209)) (lf 16443547829)) (node (node (lf 7822230220957885309074) (lf 954870335466537012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1135017068803883080) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253129368) (lf 108861181181966) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8658083937)) (node (node (lf 103914386137229) (lf 1135024766928781398) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 9298167925027583557696) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 130852219371546) (lf 15369789605) (lf 15369789605)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 1116987276057837596) (lf 15503515811) (lf 15503515811)) (node (lf 14027399305) (lf 13959618640) (lf 14027399305) (lf 14027399305)) (node (lf 1144045712696983726) (lf 8781713136357328388164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 1008893187278503966) (lf 11745353871) (lf 11745353871)) (node (lf 93091568007182266614972436) (lf 1135001675372658728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8043744303020015894674) (lf 84671790792716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 7084360467899201519662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 738671705165398036) (lf 69825498701855) (lf 69825498701855)) (lf 3252619)) (node (node (lf 122606218076311) (lf 1117019164512288870) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862567457) (lf 9372081006510169096264) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012121219142) (lf 936856480001851424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 12416524453) (lf 8486367050803601473564) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 129754385612908) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 129756331606096) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1135014319756378152) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 9298059825442386935848) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 882782501369053196) (lf 52232641372183) (lf 52232641372183)) (lf 9372081034554964132026)) (node (node (lf 12416393365) (lf 1116998270033264704) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187757) (lf 9371846805035894243374) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 107762072190996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293453)) (node (node (lf 53330676293663) (lf 8264843990133075312664) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 936847138179645452) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 14898937888) (lf 16711983305) (lf 16711983305)) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 10773348927599102173218) (lf 8265006119719660945432) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486430125394151096454) (lf 936847139119169562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 130852890460196) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268778631) (lf 756690508633669660) (lf 10268778631) (lf 10268778631)) (node (lf 385039) (lf 900814494077878302) (lf 385039) (lf 385039)) (node (lf 6375989263) (lf 738665114269679624) (lf 6375989263) (lf 6375989263)) (lf 8389566517)) (node (node (lf 99516071190675) (lf 1035923581135798318) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 1116994973712973882) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 882783596853854222) (lf 15101239449) (lf 15101239449)) (lf 140203773386943)) (node (node (lf 18143888236557) (lf 1026937272601968724) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 9298167921729048674362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520133) (lf 7231862351899992031258) (lf 59930162520133) (lf 59930162520133)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 774711505353768988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 891820490371940420) (lf 14027399367) (lf 14027399367)) (node (lf 1135037413930401964) (lf 8781541999571487998020) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10537246853) (lf 1026927927893983260) (lf 10537246853) (lf 10537246853)) (node (lf 434227) (lf 9371810767442782191646) (lf 434227) (lf 434227)) (node (lf 15101206733) (lf 130851011411976) (lf 15101206733) (lf 15101206733)) (lf 1040503)) (node (node (lf 2080579607) (lf 1035926879670681652) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 1117009267364134996) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 122055320911886) (lf 6376087579) (lf 6376087579)) (lf 70926889590881)) (node (node (lf 103364630364300) (lf 1117015865977405536) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1062934183045595162) (lf 16443613413) (lf 16443613413)) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 1062963873282097232) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 8781587036667273412678) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026924173) (lf 1135014319085289502) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 7084360464600666636328) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685304900) (lf 891789696731185164) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8523849851)) (node (node (lf 13745439023113) (lf 900825487919087680) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 7379562416274619760686) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658223678075989245982) (lf 936830091722489876) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3547567)) (node (node (lf 122606218043535) (lf 1135043454868357240) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 9372081032898448162936) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007367) (lf 1071964470836232224) (lf 15504007367) (lf 15504007367)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 810731505138958360) (lf 9597689991) (lf 9597689991)) (node (lf 7181131823) (lf 9371846795140289593372) (lf 7181131823) (lf 7181131823)) (node (lf 1925259) (lf 5682236760618164142088) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 8781650092559614853200) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 105564660129856) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 9371954888128416448552) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 891789700623810572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 14020102025499227619388)) (node (node (lf 32437673631771) (lf 1144019867797536832) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665309) (lf 9372062977818008420398) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 8191246162823429537812) (lf 53332689952801) (lf 53332689952801)) (lf 3244303)) (node (node (lf 53330676293657) (lf 774711505085333528) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 16577036300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136354878750920) (lf 1062971565098647584) (lf 136354878750920) (lf 136354878750920)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 8265042148516679974936) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 114361222430752) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501029) (lf 7305793462074738245692) (lf 8389501029) (lf 8389501029))) (node (node (lf 11342651529) (lf 810733704162213916) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 1026915283644481566) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 8707745983091911983112) (lf 16040730831) (lf 16040730831)) (lf 16980582645)) (node (node (lf 99516339658901) (lf 1144009972192886830) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 954868685662224448) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 90169483231246) (lf 16711950537) (lf 16711950537)) (lf 1148553160883421374)) (node (node (lf 33537051025421) (lf 1117009268907638868) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808193998979228) (lf 8412616123096857378880) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328208785445) (lf 8191237158922709663770) (lf 64328208785445) (lf 64328208785445)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 9297915703657241051164) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 1071964475467087940) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 8781587035567761784900) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 1134992877333479452) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 810742502201393192) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 2089207)) (node (node (lf 10268893331) (lf 1144013270727770164) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1117010366875762774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 1062927585975828494) (lf 16846151899) (lf 16846151899)) (lf 70926889394241)) (node (node (lf 18144022454287) (lf 1144037463741677664) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 9371909869724328706120) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 1062939679260966944) (lf 16443547813) (lf 16443547813)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 3825541157) (lf 9297969746852769595420) (lf 3825541157) (lf 3825541157)) (node (lf 1679555) (lf 14899634270) (lf 1679555) (lf 1679555)) (node (lf 1056879) (lf 130855172161606) (lf 1056879) (lf 1056879))) (node (node (lf 114358739894408) (lf 878300894658461736) (lf 114358739894408) (lf 114358739894408)) (node (lf 6936804533563976614036) (lf 7896071247040891846696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1071933684510359564) (lf 117112149942421) (lf 117112149942421)) (lf 16980599019)) (node (node (lf 10330428900450345598996) (lf 963875882702389312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977629) (lf 9150449847353957941294) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 7305649324896429572116) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 999903581552459926) (lf 1144052853146370172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567416) (lf 936847137911209992) (lf 12953567416) (lf 12953567416)) (node (lf 131407143297191) (lf 1062958370958917664) (lf 131407143297191) (lf 131407143297191)) (lf 3309885))) (node (node (node (lf 10134610055) (lf 900803497686532120) (lf 10134610055) (lf 10134610055)) (node (lf 163834346553378) (lf 9150593952646429409308) (lf 163834346553378) (lf 163834346553378)) (node (lf 14027432077) (lf 78074452492296) (lf 14027432077) (lf 14027432077)) (node (lf 2056403) (lf 129757271130206) (lf 2056403) (lf 2056403))) (node (node (lf 29138736029715) (lf 123156846174304) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564839) (lf 864786797510000686) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 129751768203276) (lf 14967038103) (lf 14967038103)) (lf 139105000128748)) (node (node (lf 10404369013426366930962) (lf 963880284506996808) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021021) (lf 7822284277342989189172) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088807456) (lf 114359142055956) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3178773)) (node (node (lf 10625756967207516225560) (lf 864785696656195608) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670170696942895236) (lf 135799082319884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878521512) (lf 7231970443788607258660) (lf 136354878521512) (lf 136354878521512)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 9298275989428408090648) (lf 125905692598437) (lf 125905692598437)) (node (lf 1477224663142154308) (lf 129754385448992) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104127639725) (lf 114361826410556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155211) (lf 878307490923020316) (lf 1155211) (lf 1155211)) (node (lf 130853629116558) (lf 7084333437505344225310) (lf 130853629116558) (lf 130853629116558)) (node (lf 13893165199) (lf 8707754990291166740488) (lf 13893165199) (lf 13893165199)) (lf 16980549861)) (node (node (lf 117110136316053) (lf 878307492533633076) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1135012670757371968) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 107761669537806) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841345)) (node (node (lf 33537050976269) (lf 1008923973604081750) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 13134604253569890156580) (lf 114359544709146) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 864785696924631068) (lf 11745435815) (lf 11745435815)) (node (lf 1646789) (lf 1062958370958917683) (lf 1646789) (lf 1646789)) (node (lf 140203773485231) (lf 13154385988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1216014783430770703) (lf 878294296917508126) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 954857690277511208) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 81373255860236) (lf 14295916691) (lf 14295916691)) (lf 1693423836756623476)) (node (node (lf 10671546515) (lf 963877535123947578) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1144039661221429348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1126021967331868826) (lf 7674539170375017906196) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657838145)) (node (node (lf 52229017165839) (lf 1135032459752079460) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 9371972920119112007752) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 891816085010481184) (lf 130307497435301) (lf 130307497435301)) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 7822284264148849655836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 1048627) (lf 1695939) (lf 1695939)) (node (lf 1056849) (lf 8781713137456840015942) (lf 1056849) (lf 1056849))) (node (node (lf 13959790728) (lf 954870334661230632) (lf 13959790728) (lf 13959790728)) (node (lf 9002857884217955877012) (lf 9298023796645367906344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 103363488743436) (lf 134704470204565) (lf 134704470204565)) (lf 17114816731)) (node (node (lf 10268893333) (lf 1026926277485690944) (lf 10268893333) (lf 10268893333)) (node (lf 11658630518499585720348) (lf 8412616113201252728878) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9371954918371161194702) (lf 8781388850795878055956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178765)) (node (node (lf 35736342749213) (lf 774704908015468568) (lf 35736342749213) (lf 35736342749213)) (node (lf 1614019) (lf 846775145632071692) (lf 1614019) (lf 1614019)) (node (lf 15504023721) (lf 999913472794427424) (lf 15504023721) (lf 15504023721)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 1026904287253135384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 81372987424776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 15838740588) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 136350985707640) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023591) (lf 900818893063913524) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 5682263785514463297550) (lf 14430150809) (lf 14430150809)) (lf 1139548161054703804)) (node (node (lf 120409073901723) (lf 1117002668079775816) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557073053) (lf 9371846808334429126708) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 122055723565076) (lf 6913040483) (lf 6913040483)) (lf 3227927)) (node (node (lf 319523) (lf 1144008873553674264) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 98416223059988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 8707755005684329529380) (lf 8255283307) (lf 8255283307)) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 7084387477402337886232) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 16577101844) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 936838891037130788) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152082650513412) (lf 1143997877564981272) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 810742501530304542) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 999873890375434248) (lf 7449731143) (lf 7449731143)) (lf 8121131093)) (node (node (lf 83418980840616371454885892) (lf 878307492130979886) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 864793394579767354) (lf 3825639465) (lf 3825639465)) (node (lf 16711868569) (lf 7231817309306648477710) (lf 16711868569) (lf 16711868569)) (lf 115457138711704186634616894)) (node (node (lf 8043618172539877081226) (lf 963886877818667092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 9150449853951027707962) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007331) (lf 936833390257373210) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 7895918118056491204636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 882808893070671932) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598604) (lf 7674737355146901635140) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 17985282052) (lf 1008892087766876188) (lf 17985282052) (lf 17985282052)) (node (lf 532527) (lf 8265006123018195828766) (lf 532527) (lf 532527)) (node (lf 6510223433) (lf 8781587002582412951560) (lf 6510223433) (lf 6510223433)) (lf 16443416757)) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 1144024268058640456) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867118911640) (lf 891790800135438350) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8658083905)) (node (node (lf 846763051944411276) (lf 1144031962425442390) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 10335813658) (lf 130307497681093) (lf 130307497681093)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 1135001674567352348) (lf 11745419399) (lf 11745419399)) (node (lf 14027399305) (lf 16577593424) (lf 14027399305) (lf 14027399305)) (node (lf 1076488969238724782) (lf 1062957272789778500) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892837519) (lf 1026907585788018718) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447589) (lf 1144008874627416104) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 8191048000041778364428) (lf 1744981) (lf 1744981)) (lf 16712114361)) (node (node (lf 7895918115861830975622) (lf 1135014320964337722) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 7379508373079091216430) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 846758097832902676) (lf 69825364418591) (lf 69825364418591)) (lf 3318163)) (node (node (lf 105014032031887) (lf 1135033563021803622) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543137) (lf 9298276029010826690656) (lf 4362543137) (lf 4362543137)) (node (lf 13208400242012121219110) (lf 13153894432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 11342749833) (lf 9150449837458353291292) (lf 11342749833) (lf 11342749833)) (node (lf 1925315) (lf 135805658988654) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 130855843250256) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 1144021519011135528) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 9371846801737359360040) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672326) (lf 7674737324360576057356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2072701)) (node (node (lf 12416393353) (lf 1116999922857476160) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187741) (lf 9150593962542034059310) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 8707745989688981749780) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326221)) (node (node (lf 35736342732825) (lf 7084261376612771282968) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042054213) (lf 936825696293617676) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983273) (lf 15838576672) (lf 16711983273) (lf 16711983273)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 9150449835259330035736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 12013748250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 11006902308) (lf 16846282987) (lf 16846282987))) (node (node (lf 11342520455) (lf 878294296783290396) (lf 11342520455) (lf 11342520455)) (node (lf 909359) (lf 954857689606422558) (lf 909359) (lf 909359)) (node (lf 7449731087) (lf 103363220307976) (lf 7449731087) (lf 7449731087)) (lf 7852564565)) (node (node (lf 117108257235091) (lf 1035935128356700206) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705081) (lf 1135009372222488634) (lf 8120705081) (lf 8120705081)) (node (lf 16711852233) (lf 9529720846) (lf 16711852233) (lf 16711852233)) (lf 1148555360443678942)) (node (node (lf 33537319477275) (lf 1035944471856726100) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697948) (lf 7822320312737077985344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 55531981545509) (lf 90170288537626) (lf 55531981545509) (lf 55531981545509)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 6420223628153316507676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 936856486645727300) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413527748780) (lf 891820486949388356) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11611119757) (lf 1035913685531148316) (lf 11611119757) (lf 11611119757)) (node (lf 483379) (lf 8265042151815214858270) (lf 483379) (lf 483379)) (node (lf 15101206729) (lf 9127854088) (lf 15101206729) (lf 15101206729)) (lf 974951)) (node (node (lf 5838675991) (lf 1116991672963498036) (lf 5838675991) (lf 5838675991)) (node (lf 4094124059) (lf 1135023665873649748) (lf 4094124059) (lf 4094124059)) (node (lf 6107586587) (lf 129751902421006) (lf 6107586587) (lf 6107586587)) (lf 70926889590849)) (node (node (lf 846763051944411276) (lf 1135030260728823904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 936838887815544864) (lf 15906676933) (lf 15906676933)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 9371729701549977747484) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1112518864292118608) (lf 876635) (lf 876635)) (node (lf 8657952877) (lf 936857582734803014) (lf 8657952877) (lf 8657952877))) (node (node (lf 14026924169) (lf 1144001176099864606) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460773) (lf 7379535391378320605224) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287650685304852) (lf 936825693675978764) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8389615675)) (node (node (lf 18143619768329) (lf 900827140743299136) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064504349) (lf 7822284274044454305838) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 9932374036) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 122608365592719) (lf 1135043458626453624) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304824) (lf 806221308240166920) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 107760730013728) (lf 16040911047) (lf 16040911047)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 878300893584719896) (lf 10134560903) (lf 10134560903)) (node (lf 163831125229602) (lf 8265105201110486532124) (lf 163831125229602) (lf 163831125229602)) (node (lf 8634058124478226382986) (lf 639585916024897544) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056439) (lf 999913475076243536) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 107215270019136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 9298275998224501112872) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 114358605185036) (lf 14967038163) (lf 14967038163)) (lf 14020102025498824900668)) (node (node (lf 10404224882845128286226) (lf 1144021520621748288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100906021045) (lf 7084387492795500675124) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 8707754996888236507156) (lf 70925010329633) (lf 70925010329633)) (lf 3260687)) (node (node (lf 10625612834976808796184) (lf 7084306412609045069848) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8412670172896167502018) (lf 999897532962947084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136354878750888) (lf 1071986461069115424) (lf 136354878750888) (lf 136354878750888)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 9371846792941266337816) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 135803645329440) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517284) (lf 107764756545596) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13490135177) (lf 878300893853155356) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 1116987276192055326) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 882780302345797640) (lf 14027448463) (lf 14027448463)) (lf 16712114405)) (node (node (lf 117108525703317) (lf 1144021519413788718) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 963875884916981824) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 8191093037137563779086) (lf 15101141145) (lf 15101141145)) (lf 70927023841401)) (node (node (lf 18143888187405) (lf 1135023667417153620) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8486403099391829803072) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 8707745992987516633114) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 9371702679952213475356) (lf 6912548903) (lf 6912548903)) (node (lf 14027399365) (lf 1112519962998456388) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 122058944790596) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215997190170861574) (lf 1135014318951071772) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466531) (lf 837764099965665320) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 639588121490604044) (lf 5704933395) (lf 5704933395)) (lf 2023655)) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 1144031964640034902) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 693635708623208468) (lf 14967070875) (lf 14967070875)) (lf 8658034785)) (node (node (lf 52229017165851) (lf 1035953267949748324) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 9150593976835685220424) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 1071946878649925664) (lf 15369543845) (lf 15369543845)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 7084387479601361141788) (lf 2751766537) (lf 2751766537)) (node (lf 1794253) (lf 16577708126) (lf 1794253) (lf 1794253)) (node (lf 909393) (lf 13288603718) (lf 909393) (lf 909393))) (node (node (lf 114358739894408) (lf 878304193193394216) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759972) (lf 8265006128515753967656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 76974404141068) (lf 16443416773) (lf 16443416773)) (lf 16980599003)) (node (node (lf 10330428896601853558792) (lf 963877535526600768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311925) (lf 9298023799943902789678) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 90169885884436) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 999903581552459918) (lf 1144052856904466556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953551032) (lf 12013600776) (lf 12953551032) (lf 12953551032)) (node (lf 9076870067985174806694) (lf 1071965570347876384) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9298167905236374257692) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8190993954647226564616) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 130856782774366) (lf 2056371) (lf 2056371))) (node (node (lf 46730922074131) (lf 123158389948512) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564823) (lf 900815594529030190) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 130851279847436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804)) (node (node (lf 10404369013426501148690) (lf 1008916280780783688) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557138605) (lf 8265006135112823734324) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321425) (lf 8191291198819703324692) (lf 15101321425) (lf 15101321425)) (lf 3195157)) (node (node (lf 10625756967207516209176) (lf 900814493675225112) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412670172895966150788) (lf 882803942785318926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354744303784) (lf 7305793448880598712356) (lf 136354744303784) (lf 136354744303784)) (lf 3490121)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 774706007795548188) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477224663142154248) (lf 882803944261713956) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 139104127590605) (lf 122058407919676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171595) (lf 900805696709787676) (lf 1171595) (lf 1171595)) (node (lf 130854635823246) (lf 7084360459103108497438) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (lf 16980549845)) (node (node (lf 117110136348821) (lf 900818890849321012) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 1144019870012129344) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 8191237152325639897102) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8658083961)) (node (node (lf 86322065875085) (lf 1026938372113596502) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 9150539929242110165056) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382180388) (lf 936833393478991898) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 900814493943660572) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 1062958371697426502) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 8707863109667572662340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873598982) (lf 864777999202385950) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93089501971846011145191444) (lf 1008900885806055464) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698602707) (lf 8191020978444014092300) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515448)) (node (node (lf 14429642899) (lf 1026922978950807610) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 1135043457082949752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 84672327663636) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 52228882915343) (lf 1135032463510175844) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592289) (lf 9371981927318366765128) (lf 4362592289) (lf 4362592289)) (node (lf 134705543946405) (lf 12616957984) (lf 134705543946405) (lf 134705543946405)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 7896071240443822080028) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 1466496) (lf 1794255) (lf 1794255)) (node (lf 958563) (lf 1062958372301406278) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1204243) (lf 1204243)) (node (lf 466967) (lf 9371810772940340330536) (lf 466967) (lf 466967)) (node (lf 1098995421161226388) (lf 107761535320076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816699)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 11658900736126696767516) (lf 8486403089496225153070) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8265145767599913156766) (lf 7231970434992514236436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195149)) (node (node (lf 53328528793629) (lf 6420169582758764707864) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630403) (lf 882803942651101196) (lf 1630403) (lf 1630403)) (node (lf 16711999689) (lf 1062963868517138464) (lf 16711999689) (lf 16711999689)) (lf 3547567))) (node (node (node (lf 1122313) (lf 1035911486507892760) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 9372080982320913285148) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465223) (lf 84671522357256) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 15972958318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801155093) (lf 136352529481848) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 954862088592457780) (lf 2023575) (lf 2023575)) (node (lf 15101255881) (lf 666610812324053006) (lf 15101255881) (lf 15101255881)) (lf 139104597409980)) (node (node (lf 6862900449933387776138) (lf 1117002671837872200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472877) (lf 9298167918430513791028) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806307) (lf 129752305074196) (lf 6778806307) (lf 6778806307)) (lf 3375385)) (node (node (lf 11208532131) (lf 7084333434206809341976) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 882803943187972116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 8781541981979301953572) (lf 893035) (lf 893035)) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 7379562404179991855128) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093634) (lf 999897533499818004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 122056797306916) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152083657170950) (lf 1144021517937393688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 385063) (lf 837764099294576670) (lf 385063) (lf 385063)) (node (lf 5302181903) (lf 74775380885512) (lf 5302181903) (lf 5302181903)) (lf 8121131061)) (node (node (lf 83418980840616371656237060) (lf 900827139535339566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 900822191598796858) (lf 3825639449) (lf 3825639449)) (node (lf 15101239497) (lf 84671925010446) (lf 15101239497) (lf 15101239497)) (lf 140204578824415)) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 9371810782835944980538) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 10335027226) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244315))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 8264852999531353325596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 891816092325429308) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 108864805060676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 17985404941) (lf 1008913529384468508) (lf 17985404941) (lf 17985404941)) (node (lf 532521) (lf 9150449838557864919070) (lf 532521) (lf 532521)) (node (lf 1513262256791076936) (lf 122054918258696) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9298276040562678857908)) (node (node (lf 7822230220957683957892) (lf 1026919680415924276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 963886880033259604) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 114358739402766) (lf 1794139) (lf 1794139)) (lf 70927023611969)) (node (node (lf 86321998758028) (lf 1144031966183538774) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575611) (lf 9150611986836148224064) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 8781650062872800903194) (lf 130307497681061) (lf 130307497681061)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1144008873822109724) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 999913478498795600) (lf 1646729) (lf 1646729)) (node (lf 1144045712696787118) (lf 114362497499206) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574514024582) (lf 1116979578335592478) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 7084333443002902364200) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 846753699786391564) (lf 46734814781461) (lf 46734814781461)) (lf 2039993)) (node (node (lf 1253401) (lf 1144016569262653498) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 7084387489496965791790) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 882786895388737556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3416479)) (node (node (lf 122606218076303) (lf 1144040758518464614) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575969) (lf 9372063005305799114848) (lf 8657575969) (lf 8657575969)) (node (lf 13208400242012120989734) (lf 999906875724562464) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3522871))) (node (node (node (lf 4764852231) (lf 878294296514854936) (lf 4764852231) (lf 4764852231)) (node (lf 12416524425) (lf 9298023790048298139676) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 7674476113383164837896) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 13959692368) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 107214062059566) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 9150593959243499175976) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 108861046964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492541)) (node (node (lf 828746454143238280) (lf 1135012668542779456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472891) (lf 9298167915131978907694) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 8781532965983954173972) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 53328528777241) (lf 7379409281792660979736) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868501719538221060) (lf 1112503466565697548) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369576617) (lf 15972810784) (lf 15369576617) (lf 15369576617)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 9298023787849274884120) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 1062947928685772826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8707863092075386617892) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 94568470110236) (lf 10268778629) (lf 10268778629)) (node (lf 7449468943) (lf 963864888861179934) (lf 7449468943) (lf 7449468943)) (node (lf 14027448519) (lf 7305793433487435923464) (lf 14027448519) (lf 14027448519)) (lf 7852564533)) (node (node (lf 99516339626131) (lf 1116999921649516590) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 1144016571477246010) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 78073915768846) (lf 14295834777) (lf 14295834777)) (lf 1148555360443678910)) (node (node (lf 15944730714125) (lf 1035944475614822484) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401632412) (lf 7896107289032050409536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328745918533) (lf 103364428267546) (lf 64328745918533) (lf 64328745918533)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 7084306414808068325404) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646791) (lf 13153894451) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 1116978478823964700) (lf 13758734477) (lf 13758734477)) (node (lf 417811) (lf 9371846796239801221150) (lf 417811) (lf 417811)) (node (lf 1008921229322191048) (lf 8781713103371979554824) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974935)) (node (node (lf 5838725143) (lf 1116999922052169780) (lf 5838725143) (lf 5838725143)) (node (lf 4228341787) (lf 1144030865128407124) (lf 4228341787) (lf 4228341787)) (node (lf 8255135771) (lf 130851414065166) (lf 8255135771) (lf 8255135771)) (lf 8658067553)) (node (node (lf 103364630315148) (lf 1135030264486920288) (lf 103364630315148) (lf 103364630315148)) (node (lf 12819325103) (lf 9372081002112122585152) (lf 12819325103) (lf 12819325103)) (node (lf 15906676901) (lf 11006148640) (lf 15906676901) (lf 15906676901)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 6862999529118679597084) (lf 2751782949) (lf 2751782949)) (node (lf 1486246157188972610) (lf 114361222824016) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976913) (lf 122059079008326) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026907785) (lf 107213927809064) (lf 14026907785) (lf 14026907785)) (node (lf 134702859460757) (lf 7379562412976084877352) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 9395503116) (lf 14295916741) (lf 14295916741)) (lf 8523833403)) (node (node (lf 18143619751945) (lf 954868683447631936) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860085) (lf 7896071250339426730030) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 999880487445200916) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 855771350710796430) (lf 1144050654123114616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 882803942382665736) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 13288128544) (lf 16040911015) (lf 16040911015)) (lf 3195197))) (node (node (node (lf 11208302727) (lf 864774700667502616) (lf 11208302727) (lf 11208302727)) (node (lf 163834346455074) (lf 8486466129995403804700) (lf 163834346455074) (lf 163834346455074)) (node (lf 14027432133) (lf 6051171642093026263048) (lf 14027432133) (lf 14027432133)) (node (lf 2023603) (lf 8781713142954398154832) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 109964250415176) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 9372062974519473537064) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 8707800028486463782924) (lf 14430134471) (lf 14430134471)) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 954873081494143048) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399599773) (lf 8264979113515059462196) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010214945) (lf 8781541973183208931348) (lf 70925010214945) (lf 70925010214945)) (lf 3293455)) (node (node (lf 10625756950164884652056) (lf 810742501127651352) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7822338331541218279556) (lf 1062947927746248716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 126459139653800) (lf 129750962896928) (lf 126459139653800) (lf 126459139653800)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 9150593950447406153752) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 1466400) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639781) (lf 8781532987974186729532) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 13490266249) (lf 878304192388087836) (lf 13490266249) (lf 13490266249)) (node (lf 104465350049934) (lf 1135001674701570078) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (lf 16712114389)) (node (node (lf 99516071190661) (lf 878304193998700596) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622761) (lf 1008911881190768704) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 7231970431693979353102) (lf 16711950489) (lf 16711950489)) (lf 8658083965)) (node (node (lf 33537319477269) (lf 1144030862913814612) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592315) (lf 9150485886046581620800) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 108861986488346) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 783720903631814684) (lf 6912598055) (lf 6912598055)) (node (lf 14027399365) (lf 936857586157355078) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1216014782356905990) (lf 1144000076588236828) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466515) (lf 864785697729937448) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 7231790286609372577804) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 1117015864433901664) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 6051225691885624573972) (lf 14698569883) (lf 14698569883)) (lf 8658034753)) (node (node (lf 18144022421519) (lf 1117018061242564708) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325167) (lf 9298167929425630068808) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 90168543707168) (lf 134706081079493) (lf 134706081079493)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 3825541129) (lf 9297996768450533867548) (lf 3825541129) (lf 3825541129)) (node (lf 1925325) (lf 15839158380) (lf 1925325) (lf 1925325)) (node (lf 1056877) (lf 8707863110767084290118) (lf 1056877) (lf 1056877))) (node (node (lf 13959807116) (lf 878307491728326696) (lf 13959807116) (lf 13959807116)) (node (lf 9002857885867424759956) (lf 8412580081105698816040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 7674584201973245181964) (lf 14295802005) (lf 14295802005)) (lf 16980598971)) (node (node (lf 10330428900450345598984) (lf 1008911878976176192) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 9371810776238875213870) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 8191093040436098662420) (lf 140202699612319) (lf 140202699612319)) (lf 3293449)) (node (node (lf 999903581552427150) (lf 5829873772398985314328) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 16577003528) (lf 565315) (lf 565315)) (node (lf 16711999717) (lf 108860241657888) (lf 16711999717) (lf 16711999717)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 9371954881531346681884) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 639585922467348488) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 14899216478) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 125355869429860) (lf 46732801122323) (lf 46732801122323)) (node (lf 2023615) (lf 837768498280611892) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 9396289548) (lf 15101255893) (lf 15101255893)) (lf 139105000128700)) (node (node (lf 102815008792731) (lf 1026930679290298440) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 9150449850652492824628) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101313232) (lf 8781587009179482718228) (lf 15101313232) (lf 15101313232)) (lf 3227925)) (node (node (lf 1335331) (lf 954857689203769368) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 12013649934) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 107763145932836) (lf 1925227) (lf 1925227)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 6641539521041959993372) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477224663142137864) (lf 1112496871106445348) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104127590573) (lf 129754989428796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 7084387480700872769566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 891787501600555016) (lf 14966972559) (lf 14966972559)) (lf 16980549813)) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 1008916279237279816) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 8781532962685419290638) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023808609)) (node (node (lf 103914386186389) (lf 1117010364661170262) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341791) (lf 9371900858127027437632) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 122056126218266) (lf 15906676963) (lf 15906676963)) (lf 3375401))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1008900885000749084) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 13959299123) (lf 13490495625) (lf 13490495625)) (node (lf 140203773255855) (lf 8781650085962545086532) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671480967) (lf 878307491057238046) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 1026915284315570216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 7231817308207136849932) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583224)) (node (node (lf 10671546503) (lf 1035935129162006586) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 1144050656337707128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 8191048004439824875540) (lf 69825498701911) (lf 69825498701911)) (lf 3195139)) (node (node (lf 86440483642843358226989070) (lf 1144039659006836836) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575905) (lf 9298276015816687157320) (lf 4362575905) (lf 4362575905)) (node (lf 9003074083391570215076) (lf 1062952873400696864) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 8265006121918684200988) (lf 11342766217) (lf 11342766217)) (node (lf 1925327) (lf 2023552) (lf 1925327) (lf 1925327)) (node (lf 1007699) (lf 1071965571556163654) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 1026913083346157608) (lf 1543675923) (lf 1543675923)) (node (lf 516119) (lf 8265042157312772997160) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 8191237151226128269324) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 1035933476740448320) (lf 101715094446217) (lf 101715094446217)) (node (lf 11658900736126696718364) (lf 9150485876150976970798) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9371954918371161194654) (lf 103364025614356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244301)) (node (node (lf 35736342749209) (lf 6641530511643681980440) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 891811141905858572) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 1071971067906097184) (lf 16711999657) (lf 16711999657)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 1116976279800709144) (lf 40134926082057) (lf 40134926082057)) (node (lf 129753983254668) (lf 774711505487986718) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 8191047997842755108872) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 1062971566440939614) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 138551552737404) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361316282518) (lf 1116991675178090548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950551) (lf 81373390077966) (lf 16711950551) (lf 16711950551)) (lf 2089087)) (node (node (lf 8043492070650799079562) (lf 1135017070347386952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 7379562422871689527354) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 130851816718356) (lf 15504023779) (lf 15504023779)) (lf 3408153)) (node (node (lf 15235063971) (lf 7379481339386699038744) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 891811142442729492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909419) (lf 891802894763343908) (lf 909419) (lf 909419)) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 10773132748219717271556) (lf 7822284261949826400280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7896134315035445444742) (lf 846775146571595802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152083657170948) (lf 711654512359882780) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516143) (lf 864785697058848798) (lf 516143) (lf 516143)) (node (lf 7449862223) (lf 90169080578056) (lf 7449862223) (lf 7449862223)) (lf 8389566549)) (node (node (lf 86321931657363) (lf 1026916381881040942) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639541) (lf 954865387127341114) (lf 8120639541) (lf 8120639541)) (node (lf 16711950549) (lf 693632416530776078) (lf 16711950549) (lf 16711950549)) (lf 140204578824383)) (node (node (lf 18143888236565) (lf 1008922877850550356) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084401006900703232156) (lf 9371846811632964010042) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 84670985535514) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 9371657643955939688476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 12617932860) (lf 14027399367) (lf 14027399367)) (node (lf 1067481769849749676) (lf 8191246189211708604484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 147336437276676) (lf 1026906486276390940) (lf 147336437276676) (lf 147336437276676)) (node (lf 167130062766120) (lf 9298023791147809767454) (lf 167130062766120) (lf 167130062766120)) (node (lf 14027432137) (lf 129751499767816) (lf 14027432137) (lf 14027432137)) (lf 991351)) (node (node (lf 7822230220957885309060) (lf 1026927929504596020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 1026937274816561236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255168603) (lf 8781587005880947834894) (lf 8255168603) (lf 8255168603)) (lf 8658067577)) (node (node (lf 103364630364308) (lf 1026943873429831776) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575599) (lf 9371972915721065496640) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 8781713113267584204826) (lf 125909316706469) (lf 125909316706469)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 7084333436405832597532) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 1112511167710609488) (lf 745551) (lf 745551)) (node (lf 1144045712428351662) (lf 8707800060372300988486) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9597722761) (lf 1116999920575774750) (lf 9597722761) (lf 9597722761)) (node (lf 101716973625493) (lf 7379481348182792060968) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 882782497342226444) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 18143619768341) (lf 1144021520219095098) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738222026781) (lf 7379535394676855488558) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 891794094777696276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)) (node (node (lf 122608365592731) (lf 1144040762276560998) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241696) (lf 9372081019704308629600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911075) (lf 1062957271447273504) (lf 16040911075) (lf 16040911075)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 107213927677976) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 9371810766343270563868) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794187) (lf 76974940848136) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 8707863116264642429008) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 107214464712756) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 9298167911833444024360) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 8781541968785162420236) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852675792889672658419772)) (node (node (lf 1269787) (lf 1135014321366990912) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 9298276001523035996206) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 108861583835156) (lf 70925010329681) (lf 70925010329681)) (lf 3211535)) (node (node (lf 53330676293661) (lf 8264852997332330070040) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 12013633548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711753897) (lf 1048608) (lf 16711753897) (lf 16711753897)) (lf 3162439)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348927599102173188) (lf 9371810764144247308312) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1646665) (lf 103366105989152) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 8781713118765142343716) (lf 8389501035) (lf 8389501035))) (node (node (lf 11342520453) (lf 107213927710748) (lf 11342520453) (lf 11342520453)) (node (lf 7449468943) (lf 1008900885134966814) (lf 7449468943) (lf 7449468943)) (node (lf 14966989007) (lf 107761266884616) (lf 14966989007) (lf 14966989007)) (lf 7852433461)) (node (node (lf 86321931657349) (lf 1135014320159031342) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639529) (lf 900825490133680192) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 6936714440123032567822) (lf 16711852185) (lf 16711852185)) (lf 1148555360443547838)) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298010295745849426076) (lf 8265042170506912530496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162274341) (lf 107762474844186) (lf 59930162274341) (lf 59930162274341)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 7379454319987958022172) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 13154803780) (lf 13490512009) (lf 13490512009)) (node (lf 8523735143) (lf 8707800059272789360708) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046286980775231620) (lf 1116999920441557020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 783720904437121064) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1062924287440945160) (lf 1728595) (lf 1728595)) (lf 2040055)) (node (node (lf 84023517438318590189256710) (lf 1135014320561684532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8254873627) (lf 1008923975818674262) (lf 8254873627) (lf 8254873627)) (node (lf 14967070931) (lf 9530507278) (lf 14967070931) (lf 14967070931)) (lf 8658067521)) (node (node (lf 1302559) (lf 1144037459983581280) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 999889283538255904) (lf 16443547845) (lf 16443547845)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 7084360458003596869660) (lf 2751782921) (lf 2751782921)) (node (lf 1695949) (lf 135803645722704) (lf 1695949) (lf 1695949)) (node (lf 909421) (lf 129755660517446) (lf 909421) (lf 909421))) (node (node (lf 9530605704) (lf 878297596123529256) (lf 9530605704) (lf 9530605704)) (node (lf 134702322458773) (lf 7822284270745919422504) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 999876089398689804) (lf 14295916693) (lf 14295916693)) (lf 17114833147)) (node (node (lf 31338296188937) (lf 954870336271843392) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860061) (lf 8412580084404233699374) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 1062930883167911956) (lf 140202833862863) (lf 140202833862863)) (lf 3211529)) (node (node (lf 999886538786652302) (lf 1144050657881211000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567420) (lf 1112496869227397128) (lf 12953567420) (lf 12953567420)) (node (lf 131407143526599) (lf 999907975236206624) (lf 131407143526599) (lf 131407143526599)) (lf 3277117))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 163834346553390) (lf 9371909845535072895004) (lf 163834346553390) (lf 163834346553390)) (node (lf 15906513101) (lf 6936615357632695353352) (lf 15906513101) (lf 15906513101)) (node (lf 2056419) (lf 1071971069114302544) (lf 2056419) (lf 2056419))) (node (node (lf 15944596496403) (lf 116561320181844) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466519) (lf 9372080988917983051816) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 122055186694156) (lf 14967038151) (lf 14967038151)) (lf 139104664527037)) (node (node (lf 10404369013426501156891) (lf 954873085252239432) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021037) (lf 7379562419573154644020) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585337444088922144) (lf 891794098670321684) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326223)) (node (node (lf 10625756967207516225564) (lf 837764098891923480) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412634141899923931268) (lf 98415686975500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117019166727536808) (lf 130850474541088) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 9298167903037351002136) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 2023456) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900350637) (lf 108864268189756) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7379454317793297612932) (lf 864776899690758172) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130854635823270) (lf 1144008873956327454) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714439) (lf 108860778528776) (lf 16040714439) (lf 16040714439)) (lf 16712114357)) (node (node (lf 117108257235077) (lf 864790093830291508) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 1116998272247857216) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 103363622961166) (lf 16711753881) (lf 16711753881)) (lf 70927023841377)) (node (node (lf 33537319477261) (lf 1144030866671910996) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592303) (lf 9298059838636526469184) (lf 4362592303) (lf 4362592303)) (node (lf 13134568224772871192612) (lf 8781541976481743814682) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 837764099160358940) (lf 11342766243) (lf 11342766243)) (node (lf 114912455598217) (lf 13289021510) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485287) (lf 130855037943876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1216014783430647814) (lf 1144021518205829148) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 900814494748966952) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 7305577262904345001996) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 14429659287) (lf 900827140340645946) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610971) (lf 1144037462198173792) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 7231817312605183361044) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 52229017165847) (lf 1117018065000661092) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 882808885621522464) (lf 134706081079461) (lf 134706081079461)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 7379562406379015110684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679499) (lf 15973376110) (lf 1679499) (lf 1679499)) (node (lf 893009) (lf 8781650087062056714310) (lf 893009) (lf 893009))) (node (node (lf 13959807112) (lf 900827139132686376) (lf 13959807112) (lf 13959807112)) (node (lf 9002839869819446395028) (lf 9150449844055423057960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 90169349013516) (lf 16443416725) (lf 16443416725)) (lf 17114816747)) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 8265042160611307880494) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 8707601874500905631764) (lf 140202699579551) (lf 140202699579551)) (lf 3326217)) (node (node (lf 18144022470681) (lf 6198808653873847435288) (lf 18144022470681) (lf 18144022470681)) (node (lf 581699) (lf 98415686189068) (lf 581699) (lf 581699)) (node (lf 15504023753) (lf 13959299104) (lf 15504023753) (lf 15504023753)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 963853892469833752) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 7674512142180183867400) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 130857722298476) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 125357413204068) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 864790096044884020) (lf 1368215) (lf 1368215)) (node (lf 16711868629) (lf 8781713105571002810380) (lf 16711868629) (lf 16711868629)) (lf 139105000063164)) (node (node (lf 102815008776339) (lf 1035937878545055816) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472885) (lf 9371810779537410097204) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 936830094944108564) (lf 1859683) (lf 1859683)) (lf 3277077)) (node (node (lf 303139) (lf 1135001674298916888) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 16577052686) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 8707745998485074772004) (lf 7449976939) (lf 7449976939)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 6862900449926877265948) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 936847139790258212) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 130854501072956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 4362461225) (lf 7379562407478526738462) (lf 4362461225) (lf 4362461225)) (node (lf 16040714383) (lf 114358336749576) (lf 16040714383) (lf 16040714383)) (lf 16443547861)) (node (node (lf 7822122132367603810436) (lf 954862086377865268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 1117002670294368328) (lf 16711688377) (lf 16711688377)) (node (lf 1117010369560772760) (lf 882783600880680974) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808577)) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 9150593972437638709312) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 129752707727386) (lf 15369789637) (lf 15369789637)) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 1026915283510263836) (lf 11745419427) (lf 11745419427)) (node (lf 1712329) (lf 13960110160) (lf 1712329) (lf 1712329)) (node (lf 1144045712696983758) (lf 999906878006476868) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11745222791) (lf 963857191004717086) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 1116987276863143976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 7674539165976971395084) (lf 14698569875) (lf 14698569875)) (lf 1693423836756623416)) (node (node (lf 14429708439) (lf 1116994971498381370) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 1144052855360962684) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 8781343814799604269076) (lf 53332690001951) (lf 53332690001951)) (lf 3227907)) (node (node (lf 87421577519247) (lf 1144039662764933220) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575997) (lf 9372062992111659581512) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 891820483057057824) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 8412580074508629049372) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 1062971569863491678) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 122059750096976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1116999921246863400) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 9150485872852442087464) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641470535) (lf 8781532961585907662860) (lf 52232641470535) (lf 52232641470535)) (lf 16846119099)) (node (node (lf 10268876937) (lf 1035935129564659776) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187765) (lf 9298059828740921819182) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 8781496937186935144468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260685)) (node (node (lf 53328528793625) (lf 7084252369413516525592) (lf 53328528793625) (lf 53328528793625)) (node (lf 1859779) (lf 936825693676134412) (lf 1859779) (lf 1859779)) (node (lf 15503794345) (lf 114357799878688) (lf 15503794345) (lf 15503794345)) (lf 3195205))) (node (node (node (lf 9740061028098481635332) (lf 1116999920173121560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961356) (lf 7084306415907579953182) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 846751500763136008) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 1071978765695696990) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 139649520590974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 1135006073687605300) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 6051225688587089690638) (lf 15101255833) (lf 15101255833)) (lf 70927023726687)) (node (node (lf 8043618172539944263818) (lf 1144024265844047944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 7896071256936496496698) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 9933160468) (lf 15772459235) (lf 15772459235)) (lf 3490073)) (node (node (lf 15235080355) (lf 7084360455804573614104) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 936847138716516372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876643) (lf 114360215797796) (lf 876643) (lf 876643)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p27220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc47c80fd115a0e140d44f41936a1b3c23484571e82142427a887d0dea1bc44ce830902560d0c3138381070a24ac456868d03c63c2607b8f0911113d063678f3f88d2115c01180130dea1bc43138381070a049476e88ac93931b3c358870f19f60bac405c5c70cf51d2e36785e90d22141c27e84c11391192e39187351dbe074c234845f08ae009c00d8013139a179c2ee85150a0e13f42f183ef12fe102431f89c5110626544d189bd0d5615e434584b107ee04ac1f184e71c52202c325874b1046164a76fcedf1e73117c22b8f35887e12b2736c6590caa19447364f1f85521a1478f4f2f87520f42796c23905293c7e35383071e3d3c861338f1385e20f4277ac70f19f63ab61da864293a3057c09149c98d6217742f185850cf60bac176870d052a190a4aac6430bb2189a0e9c9c90e66074a478c20304f9138e35386831d2e1af479a880a83a7074c27189d113922554796831d07560f341bd88f092ab272427189548f3b0b7c756879c935724c407e899483a727444e484e303a63cdc4d54edd9e263bd2271c9d1013a02642718edd034922c61d88f2e8f771a9c79047498e921eea444c2a9057d138e4e489d10a123ce444e868309fe228425884e311120c3c35388b099f71ac4367870a99f3027404c8cfb19f232ec0c48d3c99f3027404d81b9036633e279ec1251e770ddc1e74f3989c6274477a8edd82be3b72458c6bd09962104455c855100d138e2718f131111138e4e884ff0a2614244e486a7061e22c4789889d1136228434186bd107e1d2c40584b10d4e138c1fb88ab0d663ce4443812d1d2e14ec2a188b50d9e3b5439a88969e73027404d81cf026615440e688b507521c7c44b44e3813a026c27384e3025a14ec0e78886916327444e488b10e561c4c78988b5112e3cde18e8f0e9e2703b4789809d01323cda458c09d013222c479b80ed1e253cde0c9818719813cce157837706261a7416a4f05813a02647824f2b8e3625fa699c09d0132008c009811f02460e0c0d4491f813a02640d28f2b112d224648f8f33112133ee04e809b19f635340dd8d329e6b217441f40d180f603423cfc8370f3d3bee1e882e5052927464e88efb0136026425580d49e6703e477a4f31813a026c2a881ce9e5f027415886db06813cae0eb8f129e470c4c1e549d19392274479588f11e5a1b3c79189558e6a2552791c37b0dee1bd434e8f229e5b1c6c4d749d18e6627223ebc7d71087211442149ab93a226bc38989aa93a31ca438e89d09e571c9c39989aa9e531a6c34e81229e4f1a6437a4f258efe212216cc2af05b13c8e04c8025002609ec30e82289e431ed43a288410d793c7e35e82bd12cb3c1c42041d383a626ac395895483a71ca439b8964839f073c17981d29e3b027404c81a5115a03f477a4f1b89621d1c40484ca8f1f1d6c427878e9e3319bc3784f178dea135c0914eed915a24ac04e8f1706ae0d2c7764f17915a24ac011801310fa047407b8d5c9e2b1a7437a47d98e921f6277ac09d01323bd2789c09d013233346a58f11831a3612787c3ab07a13c3607681509e172044417c837105d3c263be81508ef73b6c3bd477d8efa3c1e42a87b49de71b6c38747bd8e961ef416f482b90ba20aa69fcef31a7d3c161be81a89e07189c3784eff8d9e19ea770c01b00263b82768c46708be027404d8027004a006c009855b1da2073277cc5cd05f93bde35082d693933b7c21f8ef90be63bfc77b89610e5e272436786991e031bc430e88f89def026c04c801b00260eac7588ef69dff10fc77c85f10be615f4359845f08ae12b423480270036273439189611df613fc18e840707a20bc41d386450ba53bf611185bc9df7026c04c801b00263bda77cc43f08be115c256809b0132006c00985151def025c0674ef59a763bce65c8ef18312352a777c3f71ad91dfe3a3877e9ddb272476c893e9d230ac47484eeb85621ac436d867a9dd30abc16942d7855e0b5a773c07b019d3b9636786f09337266c1f189829dc7057c04b4e918db63a42770c445012d3b7e04d809901a93b7604d8099019d3b6e42e880a85371b3c386429985320bc414d477783f6092237dc8350eed0b4615782d08def1bec33186f69db30ac436a833e87a70ac419c43cf87a60b8c1e74ed795b62b4c38e8ad69dab0eac3874ed389de101a3f0c83d0fc113a635684e89d1b0144746440987b61022768c1330262156c233802e9d9f1d6c42787ac8f4321343d0474181461d743a087e107cd3b361ea858f07cd3b2e1ea858f00860f9a764c241047e190a3d3c6990cf51d0e3a187a69d8f180c2354ec580860f541f3820d1d871f8c3cdc81b0f353b06297867a9d7f180c31347a3909e1e8a75ec28d016d3aee75187929d7302dc74ece9d0f453ade299846a9d3700ec74d80a29d6b010c129841300c6020a759c5fd051609b2758c31d07a13abe42a88388fcf21343f34ead90ba1ef2755c065016d3aa61db86cf1d293a9e05b844904d93a963ac8ea3909a1d92750c84d0f013a7e3c18e9d909e1d9a74dc20b0eba1e5e41e879685b70b6c16e83c69d331a1c374481f9042207a74bc4b109c93a5635885510e1d3a4e359823d05f93a461d883409d1f127c0624e8d88ea0fba745c6b10c763a2612285d29d0f13cc09b85229d0b15e42ca4e838af2170a35cc6a70d71280618083091401) (q (ReplayFast.packedGroup 6 0xa7c4724f2d85620cf2795c6e51a5d3c7615b81229e0b1e440f54f0185ca0a5a3c0c781020221343b84ddf8022377a25ac4b50cf520e641c865e9df726245324ef5809a066c779c0e302493bbe09983b303993bb60c58d989dbb007c1134ddf803e088a4d5c3bf1bbd1dce0c589aa810f213c3b94085810e00040424ed185e60f223bac83d0ee9211606f8170901f21144074e2784720a5a19dc2b1067535960f58781109a1e3250fc32b143d34fe2358d378c16182433d499d81362672699c3bd03dd33e613f8a3899cf06bc65ac289016527360a680331393037c07f49c5805611aa4dac6d5067526ce1ef867a8f9b213c3e6489d888e22723e7c8350f9d26ae195835a8ec71f4c3b14791906a1e424cec0c5133701a406c499587b211d402885b307dd263e071853302f9262e03e81f2931302ac58c49838062028a4bcc6b50d6215624b6c03101051e1e41a878692d3012c04b4649852a19224b0c4d5023d2576228845712ab0ad4159802e8f63206c3d84877807a21da4a8c26502ba025a4a6c039032602824a4c2331d0520ce40d8832928b11d4057456180ae0fc22aec56108b61572387c6b107623bca19cc6b10e1d0b4e158836705aa0b4c19c80530422038c017493f809610ec1f84931855e044418b82d492370ac448d492b83ee3a6a3b2c765109a1d323fec7fd089924a601e80a3123f12943b187d31009246e1d78338922f028c3ae80830ea320f43a84911852a091431f486d813a026c43649098226069247fc1a5110d117e233845f1da20eac2ac48f9875623a618f83d0918b026c1d38efa86630aac0b4833091770aac19848b585ce0b8c0e6485b90ba216a458c529037605b2456c2f307a1227606f816c910721c4051487d8ece1f7e42787de90f705b443ccea10eb121de05083e510e31d8c3e987e490db0ecc14a82f7039921a63f5883d0ed11f1e2428065014a1d2e75280b48e8b026c1448d2e8d7f03ec44444c990ba1f1a257c6a70d7d0afe1d98294804f3b7c0e9846908be115c04d8023002612bc78282bf0a0e1a6c28485050e961d1437a86f70ce219cc264811d004d1ed61d38f2c89930c6c26482d3042e189a013cf050d36115c01380131e66136c77683ef0e36187447f47459e0a1d14011801306ee047476e474b8d621b3c1d586f50de23cb414d837b12a90afe0e984af06363c3c2578f0503a6008c00982bf0bc613240928f051dba1d16456871b1169132634c831b055e0ddc10d82d2857f074c2578edf1e0a115c013802300260fcc264871b116a26544de82bf0a263cac1f18f3d013a026479989ab0c97351465a81891a6d0afe4ca8683116a1a9c04e80230026047c4418f33062203e449886bd055221043a287b5057e0d0c1a58ed912891326782846908ce117c04d80230026192c0d7874b0c7e21b414c811f1e6621f42f384fd0ac621c44348989132a25b4264898290e3117c234863f1e0a229c44d88b509922282434ccf901f203f4434474b804e115c00983f31e0a17742ef898f136a22b44bc83e310fa27340d7846708be027404c84ff133a158c2a18d9119ba06246e2464b813a026c32585dd118a0ea40e6813310f9192e013845700260fcc782846908be026c011863f053221b408f8f3310e224444418931132a26f44e2863101f6192c3a548719e0a008c009886d023e3ccc22f801b10e21d2c20784090bd213f443b84c9124a26cc4c4887901f63bba43bc0230026047c013845707e621dc4508983133603e46b248718c6618bc484486d8a2a144c2f4474b9e0a008c009811f1e661d2c288887c8e97008c009811f013a026448d896d113621c407d8d3e8993117c013801b09ba103422b801307e63c14011840f0bd2145408f8f330e960fdc31784c88e972424494898b10f618cc07d864b87c63592264c09d0132339c7148d971ada0f8c0c6889c895f192c76f81d308d2117c22b80270036004c25788bb1d5225a438d89610bce177428384fd0bc6252420383ed12ba18fc4a6895112b20fdc31783e31c5112be3258edf03a611a4233845f08ae026c01380250046006c00981af095e25842f385dd0a0e13f42f18949080e0fb44ae894d12a21d2c4ac83f712d2158c1f185431c4d12be3258edf03a61c6c4b486cf095e1424436869b0de21bd423484570046004c48f84c911f2189c1c0811c8993187447444af8d9e1ac4234846708ae009c011894d095e2544260812d099214ec2718307122e1a7437a86f10702189c15788078b3a19ea264c94d095e254425880270046119c26086830d4e22c44e485d90bbe1a744ac8949122e0f8c18386bd09922102257c6830d9e1ac435384fb09fe15344a4886d0e1e33ec458831105e6172c2ec86bd09e6256442084af07c613263a2880709911d1e4b288888c973b7c0e987350e8e192a43ec09d013234cc43e48f988d2115c04e809903521bc4448c3850c4d1d1e36787470d32178c780487d9dba3d0a3a3c6cf013a02643a385110a0a144c4c7887d1e7e34cc0d2869d1e3a2242458c6cf0d6211a422f8ef48e8f11a4233845f0136009c012802300361d2c2ee89790e8e3b4c2e58cfa8e8f22c449f82ab136a1b3c7a086670cfa1a6c34e898f12560f8c1a287470d62153438782f309e51d1e4c7899d096223e43dc8747101213227a1c1a5115923e6180809d0132) (ReplayFast.packedGroup 6 0xc5c16a502d875a0cea815c3e312b540a6148829305f9409e0e4902583960bf2811c0e3030140860d780c48b3f0fb41f7859f1f3d407e17e86c50be5407610a802ea0371ecc15e501985c6074280bc1b30a5205b280ac1931f923fb2809c3fd07fe12042725011852626727afc07100e60bf2455c1c31ebd14b6295852d0996197e404865e901b12c427284cb11562032807c6970d8a3ba2806c4d507d9402e00f8228a01334dc75b500782c2056417e50058f8a2052801ce9d01713dc61ed8f70a0033fec7ffc1ed1ffb1e443b54ee3808e3b8a7fdc4891ff522760d8889d01693fee0dc80b49ff30ebc19d44eb89d613027fbc065090a06c40c480b51d4a02827fac6031d6f027475b4ff3875e1f4a7f8c87101413fbe01e80a29fdb05340404eaf892e21ea753c28903ee3a9a197c32d065e3aba078c1f7040e03c439f4feb88ee09dc02780ae9ee3180c7b84fe9807a3f5a7dec4731f793f9e7e78eaa9fcb12240dd80b89fc70474351811e90e321c41f34fe18c0e3f7e302867a9fbb047408f86a31dd13f6e35082d89fb30ff414185bf0c853f5e42780a29f0717f40fb8f829fab161c1f3496180aa25827e2c4731f893dee30184971ef51d96778876500fd3f0e2448fc29fa703942604fd18052089a7e2c5b91e8d21a61298fc51ed1049e1fe88691d550486093801502413f3e3b3875b01453f3629a867a922f094c48b4fcb875a1f4a7e4cf4b01413f1e75a8fc59e96260a7e1c1bb01693f064c18fbf8eb23a8c778484f909e1d62081c2050205214e3b087590e863a8c4294fbd8b563b527ddc84d1f731d9c3ad80a49f6f037c7dac73b1f5d3ece2d5843910693ec61f983150d460b527d7c759014d108e21183ee9f5b015c2dc83f2900f16a44034fab876a1c327d4c42d09293e9e2278fa588ba189a3bcc82f0ef13e8e02a85ab09aa0fca778c48b1de13e8630386051f3f1334269867a8ec71f943b180a09f23012c26a8f909f3b1a6c37a4139827204f40174f9b9d4602d27ccc767016902ee05d8e9d04d93e5e34f84da9f2b07dc1364f938b96101275bc49b1d6d3e4621d83ec9f1f0a240068767016d00363d185fb05121f0c006826c9f1b17ec3e14f8b9ee60f9a7c4c2891d723a5a7c3c41307c91ea63d4826c9f0b14940bf47a98f521ff27bac1fd1ee920b63fd882c9f070a3c1364f8189ba10022ddc1fb005d1346268867a8b4f169c2dd867a9eff038c0be4f7d806202827bdc5cb0c8520e629488389ef3017405a4f77892e101a7bac5a10b8e1612778c05d1d793b4e24c807501893a5e2fd828904dd3a1e13180969d07157c4dac6db07620cea4a8c28d1d5525260dd88b1000e02d243dc5cb0811217600480ba90ab01743ac8ea3016d214e05b800904d9213e751884d85123aaa41ec289016d1d0601e874090771ad47434839807221ea41bc04712a1209e3558948904b06347784495892a3b4a410c6ab1d05171635585c48b831aac2e045c38d56170a1f2c3d507c90fa61ea83e887cf0f541f344e58d5a139240dc6ad1d2d1aee35386ba8d7b1a9c35e44e78d5a139a381c6a90e051c06354870088030f5c20043f987ae0fe21ffc3d707fd0ff61eb83fc85770aa415d42bd85520af2160c2a905810fee1eb83fa8fa70ac44da47a98fa61ea23b7c7d30edd1f0e42787c2801f213c0074795909e1e52409c8211025202641088088fe720843f94817906e209a3f8c8370fe11fee42a88388ff3215442947f790aa20923e4c8550f911e2e42e878a8fa3206c3e8412f907a04ba39fc83d0e7d1fae41e87ea8f7f21343df473b909a1cea3fac84d102d197e41d865e889b1fe422647c38fee11323e0c7fb08991efe3fa844c85bf1f0c16f47798f820b7a39ec7bf05bd04be3bc812e801f1cf4007473f8e7e003a39dc73b001d3aae2428eaa9dab012c1f7493f87b224fa4a2c09912890a6e358829a8ac30f642b04e8f8d623b520bfc09d02fd05ee04e817a830302740c04183813a060a206c3db081910161ed84049d1b026c74740c581360312385c6b10e1528061858a0086830ac41a0433f85620cfa386c6b10e1905f604e817c89830f7426040af813202ba1f6c3d907d91c46358871081d70ad407542d5855e0b52744c6b31d11174e35985d288170f6c205440787b6101a2c2c3df0b090fae1ec83ea87e70f641f943f187b20fc21f7c3d907dd0806159820089e71ad4279483587b23a3240cc835103121ee0c680df10f6029a7b9c7df0e9d3dc624b846a8b5f167c2d7867a9ed701ac7b54f6f84963db62df85ec9ed701b417e47578fa61d5a7b4c06312d93d9e21f85209ecb098c1134eaf85be197c75787be845b098417e4225845a005c1124f638d321be27b0c4b70a713d7e0df82fc9ebb002c0b84f5b8f1a07ba7acc26505f91f6e3a187888f8b0b7c3ed87c49c97392c23d8e610caa39923c1c84f0f053bb67768dd69eaf00a4091485f90be210c35c4f5581b605b27a9c5f30be215f42e94e4b9c96391e7238f518cb2396a725c6550cae392a7a7c3d908da0fb27a6ccd91b1b36ec0c48d8c9e971d3c3adc84f0eb53d262b984ac9e8f0f6402b83ee931f02744c74f45887e17a27a1c6d906713d0638786449e7f2bac573871d15dd3b4618e8ed102c90cf615883af067906460c88197031633020c8cccd0322361279ec8cd11d6))) (q (q (ReplayFast.packedGroup 6 0x26e44ac83010d12008c144890710da230c3ea82bd0406188c13e47d586da24ec1ca837f124a0c043d98f0709921f548a49141212d008e4538457013a02640098023013632cc06780d508820fbc68f803d113a1d743f083e9098627440d25141836245028a4c36d070a24ec45d89b8a28f143c08e5145825605428a1c4c90f65450643688c28f430d143d0513f875a0a5289ec689111144ee34282bca2731a7477447a186a624ec3d089b89ddf027404d8eee91771b2c45d51378d921c0a89ac3ad06813d761d686448e971d2c7be47a1813a0dbc76c426f8f423a84137826b08963d72899c6bb0dd21fe442050038916400c7c147d78cfe1f5a898c3b5211d44be3668702a25b0c54350821b05ad3abe2148eae888f111c0b6512b87520f32894c31905a91136242844c8f9f1f3c3af512783ee081a223c4470169449604c821704f5448e3a8807e917f14f42a088bea2430de41e7406186660a5a02fc05f00c1434e24490d2a23b013c88e511f878a390a88ec273015d428e2fe90a2a2370c84133511985ee099a88bc31705a144560a281f2a2270614052511188c600ba7cdcf9b01013b760088edca21f120c87e510d891a10ac885c06f0811442618a82d0a20f0b2411150af80ea3aba2d2c5b70b4a19ea7f6c58704493f662298fec85830c1c16047c585560e743e24f4786f61bda766c1b91605271604e8537066a27123e0c46d1e8d1e1e2d6847704ee3afa226c0651d461f9c7ec80b682e317ec195844d0f821e1c3a18171001642ba762c0431d9a1f8c3a188330b1e07dc2fd8ec5215e184c15b83290dc60e3a882c197014d440e01b841707c9440601e83e4a1ff15e42fc882d104107e60fc8820a1fb018c1fe50fb8b5a189287cc46d083e0fb2074c0e9098121e643c80a0892b01d41ed8494a1ef04b440d4e6788ea0fb2503c3bf140d376e7338de90ace376a87ac09106420592879c48d091e13ca878c1c50305405602e901497372e6c1f18ba49ccf15b42b58e66a0ef41dc04050ef90761462876c06308260202030c0610f793d5e0298f5704552dc61608f0716e1435e1e78a569b7b12c42654b719082427a503c3c51b7927fe86b89ff01f2281a48fc91f0141281e07b8b7093ff27fc4ef49dd829a0ae44ee49ff93fe03f450350eb83122272874c0750932101a7c9c4971f25439e52b8a5907c6297a4e2c9c503014396008900aa1c7259416050e180a6048c86fc029045143760a681eaa1b7121485950d985120a9a86bc9df149e03ec52c50d588fe1292869c1bb1ef1434634186baa19b1a6c37841178aa20edc388410b822e042c0174b0380ba3e6c0414aff96062c6457f834516152c0e8668b03069a2bda866c34906a62bd209ac119219904c609a8131005d25267508ea3091225227f8c03d1fe1433e09d802ea19b1a8c16b481d90b62072865c04107c928fe51f8611148541163429044a193132442850c7807a220c1f250c588ca116c861c6b30d6218fa860c05d010542fe029811c8e830f543a04e9f9fca22c674f88b0a17b3dac04b440389e6100c291474b80ba1d2a85dc4f7080d42e603283fca073061c81c50b78312029285ac6d5067942ce03283faa1630574162c2c5023942be2fd8270a15b018c1fd489d807a02823b8c14d030e037c08087711d463a8444e50ab885e025c28184068c5708cc12b46258c4a115431550a98a9a3a3a853c53302fd08fe0178955047e0bf2380c6d10da611aa1d0c3a10e014296008801f0455428e145826ea1431044252509f8d0a1af284ec6cd1175426e1ba83cca1331b243804f258d06054479286baa12f0e641e34ed588da3b5284ac3831261424e09480fb02a10cf60ba833c8faf1cac18586bb0fae0f1a848c6030c51423e3678338a11b11bc25647fd837614a43fe80b4a11700ec051508989823f7a843c4c11fc142160a5880c83f307e411a826ca107180c3115081905a209a81dd03b1efd3fb6232862689b300cc7f644d189b2134283fc53320fb066c7bf5077a0ee12927cdcf9b0e9941ee35785ea9fbf18ac31386d11fbd3ed60fb8fb4a0f316ac75f48058ede20127ccc0df1f3141de3ab8804a0eb018c80ac031202941ce0fb820aa0e31fac401506f8072028a3d5cea30f5541b624481b9017141ae00490489a7f0f6c69f5069803a025a833c53303a93a5e267867a8167017474b82890e861db40595065890a3e22831c6030c891ff63b787fc90fb00dc24284131ef221f41f3498f838a263a827c6a1209d418600480829f17104c01b8f8aa0430a0c810505f86761b742354f2d8daa3cb282ec58710693b0e761820aa0b7161c75f50598eae020a7c5ceb50b1e3e2a82bc00700fd41562be867aa01b013423a900ca0a714c4235505180ca121405a504f843e3ba27dec43d1f79403621c900c9a7f125c69f504d851a02e2825c289209317ec1364ff383023fcc0be504780de0f6c2178494a06701bc8194ebd89163af2822c3070d75410e17b8296a08307dc007503f885a3aba7d4c07507b63ea281ec4c307c91b6e06f901687631b6c1d8870ca0770ebc0c046e78ff21b9a2d1c5370a6a168c2da867a913b017444e5039806601747f6874f0e9a1e0c751889ca06f12140d88f789f330f5c03281b1001e3e6281ac2410b060802819c4311d5d3d6612e8f58a063058c0ad82fca05f) (ReplayFast.packedGroup 6 0xdc1ea83e5239e0f9c2c685891f5214b40b851e3a0c235c2241c5f709061f0a830d0610fca1d5c8f0c4d900c63ea4722506181be061c0a6804f006e0f541f385871f52391403184d90e9e021c3e6800f01fe07d415b822b04e638641de832b0c220d6a765c0371d96163c12987e51d4e1d5c83051cf87ce0f942c384c3239d20b6294817089d70eac38844df899e13aa0fcc4df0f4617ec7c681f90a4e20b28efc4dd2159477636e833ea3b708cc8e144eb81ca13aa40ac7c51029476615c8206a3af07f42c251d58cae43828e9c6590ca63a02870c6591cf136f626190e08cbf12c432f8dbca3a31c1437051cf809e09cc0d082c9024a00a411551cd902e1652811c19b2045472e0ab80d8a3931a2c8e1ce85104220ac4114157818e055a0aec15d238540968148e8d233240928dccecb23721f8a0abc15719d53a1e02484451d0d410e179904289c30d4c49d42d1855e0acc1144285842e0c541bf82d082af031c32b8cf081c3011c0ab80e1023d097e0fb8eb284b3097c12c82fc825f0a14143873c81bb0374033814709c204ba8e3c4451dc547160ce8180a3870b1c85f51c1852645662229158a37f065469951bd8bf63e528c0c04904be46028c3c499230d46e602191ad8b1e469e2fd87430f3641cc1508f94a147428c8d391ad23711e26299819f04e6429c0be833301ce08b47e8420b829a1b6c3c487850f361d4410541719c32392c0b851bb8336013c7f190bf023e0b1c26788ab0cf614dc83e51b99c8a104c64f51b783f622aa8d6c0c7235946d614981cb1d1946c624e91b1133a46ce1498291206146c61318069039603048cc9030a35f0f142b581eea35b469c67551ab84ba17342f84777915603043bb51a5893e46928d3d0a3082e10448d38c9686bb0ae41ae510784e6441a116c25b045946a60738182a34f428c063841119c946960638263234301a4024809704c601a48088291233317343bb501182c640c44559010a14746648515181858e088a851d1a11cc11e060a686db030e037c3c047db83160cac85187db2301468e0d985290a8905c60c58170a343193c8d047c98f921cf28d0c40f215e398a8cfc0e30336047a8cec0e3033a42fa8cdc273058545be299916ea333466420b840f215e195c3298caca333103c06390af0cae194c67b4d9b8336241a1e0c3c103dd35de7358d770db6366a8cbce5f1bae366436d8d70a32b20948ca81931b0946564128d3aa03b088480e4fd1802a3f428c9c2af056608aa6c6c09f032236328c8c1971bad463e0d6916f035146360e2918b9d1a00740c1518988a6119431451878d661ad403a840c931f06140cb81931b1a386c4c78d5ca30b36ec0cc8d4a82b315442ab851c828701c40e484f101c205640a15183856e0b246b8814d09b2001c07f51818a5206cc0b7517f856a0ac40c0517d8ad215b473a47cf8b0e188a1acc0a70f9e0d628bdc5730abd45e6071819d00a60b2409251778a6e3f328bac4ed0cf545ce00c802d044545c624e80c485870b0c112516f81c6060a8b6c6a11dd145ae35a813f05f90e461c48175072141ee359907aa2570c4c8954fed9fda0f9a753c0431d4d3ed601d8fb48ffb12243fe4f99890a3e622cfc4390b3d18f667d863c8fab1a3c3ea5003851e400a766c4891d9942ae03790aa9e4b0c447925093860a424a832c06520c9341e2428d0692770c1c49d512f8d021af2882c03122091dc60198770a163011c858509b8626426a85cc48521710e7e1cf912e85831a14160509f860e427a84ec39f213913ae29784eaa2d312740e583b50189399e0288e66826b0c5c09a50958d3a42527bac6091ee9459e2f685f32156174a8b2c13303a9458e18983d0858b05841624ead9d5a18fa8b0c6fb0ebe2532883c053220d21de1ea8876928b01444a24ed5886e3b528afc47b082a43f28aec5bf1f02156a8adc6650d26174c2f65159a062025a8abc48d080d455642187caa2a741ac41e47a58f2e1e928a8cf4b0109453e084802e89df13bc2168f92894b01d481f447d88fa12928a6c05d1ff526ce1ee89b2a297124425646db830e1b6a8a4c439132945060cd898ea27710cc41a5125889a1d32105c07f0012082a3d7c7970f5d434621a85b30f8142ce27a8406a0b313d420250018c8611741db860b1d293eb60288f4d88e610d42d583ee884311cc2108f238b560faa761c4731f593a9e76183e69a1b094c02e8035137112962b484a49a0f104c8594cb382fe060c07181ac93a3122405a49bd809a02ba4dcc08312cb1d34751874f0f463a9a4acd0590fc9191e0dc90008c830dbc7e5445d8c8e1174320493ba2762594822492588ee02ba483c0e302f516ee1ed80770b7523d6278855a8c7b1c4438783ab071918e631c863d08d5237636586e8918b1a3444448c3813a0264453c1911e9921b629f90f68fab03f46de47b5846a18c441047a18d020c3c35d44af862243420e9c30f095d008e18584ae8027004c01389b900461c544de40238026074c011874586363c3a011c013004e26e439789588027004c3a289068027026447a8023068609ec012801301361e844ac87b5074e3c8c11447a186861e844929125054a2372011c09d0132026c01187d51966341c0c48d0c8fab008c1448907118a21b44ac88c303b2379a011ce2111ea11a422b8099114e0dfc1c29121124a)) (q (ReplayFast.packedGroup 6 0xf9c3ad88010eb21f9c75190c71a724352725cea30fce34e257cc5fd15f1380e3978b8e9bf3122461d4ded8312367a6edc2450bd537667ec90889b7b15b473c4dab82be1f8a69ccd392172436c8288eab046a20846d4cf0b10d9360e1d586449aef01bc8e34163856a058a6b9c19d1efd35ae35986af0be12be601e8af89acb0abc15982229a733aac31890b8995b065c645458187be1604235480d825620320abc2af02ad326621484ac989f01cc8cc4c4d8b1e46f43d29072988f19c43784c458d321bc261dc05d1f3530e6358845c98270dac0c04b058052005c0924af989162676147885390a6028a43dd177030521e605187610eb21d0c7519152905b209434c85f2904b17cc2f8857d0b7916862d885a10cf520760b084d70a451f960c481b3235d1f8e164919c859f1b0416784d70d491f6e2c38dbc8f13094c8a8908a890f121c8d14595898234da272c53323190da60af8e86865f148c26784f2864f1b1419340e788263da2047c0e7011e06320d1c5790d16165478d882882b7062443c8368811f023c197815b0346193c6ee41a382b6023c0738069065e304c60887db23663a3401e80a30ec2057c6a484451826304404f81af0346376441c8d83234a13920d1cc131822068c272d1ad1b55056e073809f007a023c19780a30ec21d643af815b0f1213940af81450f22193c6ba81931cde15ac1e281f289cb057c75086550fc620940af853b09c91f8e32a853b1d4213943f147898f12039a3f1c65510391c0e2b583c503e11396131849f088a313c62691a11aed058e157812282b7039c047832f0fca1c0c272815b02c601a474682930522024432a887b0fc620b243dcc47188a40c23f1c0690fc520b640e803d01461d84412d1a71c0520762c78e028fcb039c01e832f01461d7c3c88761011e027c0d787db028a057c40e81eb0fca0f14047864f1cdd20760c981891ae6071469c47e5828a06bc0f583c51cd6313c62681a3235a380a3f1cc4f189a40923edc0e7065e1e26047870380d23a1c01e80a30ec246b46ff452ba1161d843a1825e86d3062480b432f9cc2023e0478411082e194c32b832f0a5632b2197c32f011e103c32986570cb20da4740456f8d3216f21b4c49900d221ea197c6570cb2023c2088e5a861b1c0c40e856e834701a48d88e86811f023c073818d813e03620abc31305f9023e32b91d3094a195c8e98f51011e11ec073803d02ae028c494875b1bb61f6a0abc0e7088a11ec24f8069007a027c04d815704fa028c494875d0fc20f9c2c38659031a057c0ad90f5011a41ec2f687e30b9a40446d4418d93e636a46f681c503be2a220abc0e700d200f404f8e8704c6028c3ae87e107ce161c32c8788828f1b14290408f82ce18b4073809f088a055c0248047011a023c13e818d14762adc4f990c71fe2068c186868b0fca374461c8c3b1bf235ac2c5824d040a13140a3832f15f20da458247e5807a028c3ac87e7218e1a2c261847b12520a942b28b0f0a360dd426e8af907f208148ed4157888a393c073803d0cb2055c051875b0fb720046f6847d1cf9055e073865908f6059c034809f01361f6c13e87e3218e24a4261856502ae057c41281a51475055e24f8069012e148c28d81570d5e13c44ce82931eb1055e132849f0396072406081571d2640020abc265039607240ab47e391da25523edc06901ce027c743826302be06347f885870f1341ec63091b0831b06240c68d4e8eef135c16781228b7718ec2f5452b894a3262143d1cd102107f636282fc83f318ec2ae417187aa3e320abc25d088a3d648b5814b8d5e1482073d0a302ae47548e58dd7193e39847658dff193e052c730803707aa039c3a7874d0fbe1f9c1f3858d0b12397c61e8c410c9e0a1c0318481215a07e41fe40e7993e052c73080e702e200dc72f852b028a1e242fd804d006e0f546218c3f1b32038c0cd811f217e130c16383e50fba07f472280630106092c3bb41fd81c6013404d83db00ea16ec01781fd23751dde3f38c3f1886391472583fd0f7e16fc2928f7f115601cc3bb452b8a560202143c2871c891e2670c83d50fb60a1c4164171806e473c0b887e30012018c3a18e451d660a1e2528e6281cf327c0a58e6101ce38641de8e5f050e1d4c3c88d71029a06540f987578ad63992143cd710eae3982073cecb01ce37fa02fc05f2035039e01b82871b321e243a787df07ce161c0cf911d08a645fc62187e504b60984455817d02fe039c19982fc8fcb067c88e845322fe09cc0278fd12336089c8db817c8f1335c43abc4d90a57018c72284a509cb193c731428782ce0a1c3a78783232d0a1e1398167006e35c48cb814d030e1e1404287750fc2092c8c18fec84df06cc6b286da8297052c6eb4171806e473c7b980830102092c0a291068297327c7308ecb1bfe052c0b891411b3105c664f814b02e21f943ab91e11ae105c67d4803707ce161c0b88e19077a392c24e8d711b3239140a68195038a14cc03184d90e9a1d4c3f3879107f607cc26e85650ab505c602782732326310c6cc81c50f11052e64f8e611d9637fc64f8e6123c614ec01b83d520c21f743f287571f521f9c61e8c4102ce391403180830102092c12a824f028a052c8838e191c963bb41fd8e1902e20cac295826f09ca0a1c802510783420b248838029217d418661e8c4120c2) (ReplayFast.packedGroup 6 0x140c0af82d7009202447e881fb1fda055c1d4817b0aba4654926ca231e2728f45218a450e2e39d2280c3cf062e140428992411e264922925c43f01b149261b98fed07a20ea42ae8a8d1ce2491e32a8e74a48b11c405751118e521c5c59e430d8e260c327e6d07b066a3f32234c4692221119e2338461005d3a4e2f98e930bd1490e06a8089018949061e7837706e618928abd1571b8548fe6f08cef0312367291ec17f027548ee18b83d0861b1b242a083a306190cc61ce8330a4730d3c46e51379086074a48fd22b123d217e2a08a43148a290442f913684af0c3c1188256a46f41dc2f9523588ee188a919ce1d1bc6062c6cf52319c26370c0c58d8ea45f00243d4522d9bc206546bc522b889e114c2af522987520742913c3a70486055a912c72714f529ce3938a7283f707ec113499d891617dc4ce45ef8d5e1acc2f752238a8643da7ccc0411f3148862d685f2a43f384c3728e3494f729dc38d8a7a94e729dc3998a72a313329472684131c65421e3149189210d29be1d48a6e9fdb1ac41d5815695d30e9c359824502ad29be53781cc94eb1c4c5744a6f9fda05ea535c3a50675288e5118a2714d6150c53a4a278a8214fc5374a23944a288c29e8a26a43b195c3278e30a43718c48e1520d8a021024279514f822a453a11dc23b24190a7611c80c10539446619090f50122446290cc6cd10b60a2c1d05153881e454a2cfc0990b3d416e3ef905b07cd3cd62378f34a42f09dc1134df9837237e290acea51ff5484e01e8fcf1ff54846756908e90e300dc4388982824f01942428126a09b06e4826520f842e26ba906c237005d482e34086ba918b0d2c07b88c4a4131b5c3854ec78136127c7634df186fa1bda373c685208a1b9c420420f806a01fa104c20f000a08226c4cdf1065636225bdcb7b068a2e828efc6630cde16f2851c55103a1326e1fb8c9a937b06844de507785e20b8c133505f8f0e36d24dcc0351371414e299907d2046071c8f0905e9c97156c3f391de900b41444028f72978f06244a4875921d5167e0288bc708ea126c2cf4d8780c641da48fc48f095921de23f8041014221dc7f8891f1c961d622cfc3d920a6167a5e3c45521452cce1498e8c8b5f14dc29a85ae965f12e425b8180937b11dc13c89bc951f0a444554a4b840a13824d7c3152271268e1958d869333085c80748cb8e462f1a460c493095922fe1508a4a91471a143a39044914322844d789990a862302450c8bf134614fc46548879142221c29f88a2951b2a345978a8f0a862cda546cb33151a14f454b4b338a7e15045994c4f85ca0bdc8f4816488fb11f44028ffa884b012c212806f012d20760c98d5c8eef096c62746c38d862072167c5b1059d06de029877681bb06dc06e478180661e02903c0c9011d40ee071903a982346dc6084c49a36e312287fc58d21fd3aee36b846a9c07380c5da49b9909a3aec4dc512384a600c48458e9b0eba002489152058f1e2272093c6450c7e0a0c2df8126892b109c24a4e6b882239aa82ec03504a6020a4dcc9b904a6103c82e9072a147182c2cf496d92da16fc12590a2a0ef11ec20a9076a40709dc31352019d5a0a528ffc5cb1ee247f631f8ead1e8547ee75a8413224947e627a90e8a3ef104c22651e980aa47a28fac42922954136245904c9e0b3c143b551f3878a439a8f8c411220147be34c8f190b792f2639a8bc8a3db1c6c391871517510a761d9829c97931cbc5e451eb8e361c8c58b4763807a1d8c1f447ab85121eac41e51e9886613547a743358a6e0cd243cc28910f1479e24d8642a3cb463c85351e3838a157a8f0c19f223945c60349170a3b706c482844e18e561382840c6ab0af242025e2d1db23c22e7c3918bc4a3c31c8439c8baaa3b71cd4399871b1745474e02982c9045516163028584a177142c85d500b8092402c04b454f8a9e152c235413b897a04ec07549d180ba2742615d1b71855473e1d583a50dc1126603a8499081147363c1816c9373094c4dc40a98b5a02a28e5c0051d6502a615982af04ee3fac054822a937301744dc442d885a172c2f851c5898e470a211c473084546f621c8fc4884716ac211507988e641e28ddc275071146de32c8c5a9337266c74651b388e616ac31147ab8f560a9a8d8c3c51c4146b630e85bca34f067c83351a59d3a46f28d1d1a303be075c52e51a39412076c4ef51a18df22bfa812c1f7007e4092833c2eb05de0ac415a817b20ce45fa8cec5d50a3d247e01c891ea33729941a68a52a333011c0af8162a32f09e449251938312365219ac0e3066a47128c6c6a10cf5460e02a84d508720fc28abc1891b1d3e8e2398fa2a2a7130c7335151838a03128a0c4dd0a4141be01880811e9641ba851c4390bd93c8e23984391e4520e60d98838a0eb104c83a50a18a6607140be5089838a45ba83dc0e3238941861ec804b12a923de473820511ed03fe01f8195057203fa812c2b9041931360218c4ca03706246d0501782663f72808d16d22721892138c2051e3d07b68be81ec82df32040c48c7a82d705ac0b7800b089609c226cc05d09b13fb683381809f530dfc0914c13844a3f446094f9b9c3a065c6f14f8d80de10ac8ab4f7388f642827b6c23f04860bf27a8c7df01f20f9264cc48d19313a0634886f49cfb10fc2478573211939be2c38f6c9cd700f4051875d0fc2)))) (q (q (ReplayFast.packedGroup 6 0xea41d5888d042a04ec25e90a702fe14dc32690f320aa483210ac221042a1a84157846688d3055c04383cf0592024c28c86b50112004c11082150d420dd41af8377055e3b7c326891f0d4e119e80e846908ce15fa353c519027612f40bf883b08a63262326c08901aa490c769917108b213cc25e901c8c7b004c18b815f1ded15fe37089b282af0c5c00981570436495a280c53320f5117e1ec84510c5216f2187c17b020907fe38a8a7882af021c1e7837306ea0d7c1bb831702ae08fc51a8a29146e290c52083d107562914389921903fd08fe1d383d082af142404383cf06e60d7c1bb8343062e055c5608b3b16562c2c34183d11e1e0ea459f8a950d9a0c3a0abc087079e0dcc2bf8157047e13fc598423f810e0f3c1b9831706be2c243658f0f06863cbc59e8a9306621f2c407922282af15fc1e7837306be0c5c0ab8ab3047e3c3c586423f879e0d0c38986c90a01055e2bf8687079e0dcc1af8343062e1b2c11f8f0f15861c4c22f8e9910a2132442d8156847f1b2c34383cf068608fc187c3310f96210c18786bc847f0f3c1b98343062e08fc8998f2f152d14062808e988aff142404383cf06e60d7c55c8b29160e0c3c365863d165a1c4c2bf463d8a120f3c1af8373160e0aac0438b290d4e0d0c18b8fed09fe3cbc1178b2515160e74198812d0f9115fe28483cf06be0dcc5838087165219fc91c8501a26e215a22fcab3219229f211fc3171e1d07fe41f81d282af42741cf81670a7648a208cc6830d71021e28a8086821326f44a285bc810f0abc1e7837706e6004c35086af010e046408482c90a062a441ba835f062e08fc1d48a6f02ae026c03980c3229e07fc7e6922909be19ec2988f0f0ab1113e6e6919319c905be0b78c66882f455c66d423f879e0dd41b980130a2e021c08a82c90232057c281850106be241c084823f08be113c229855b08aa105c2ea86430c7a2a3220bd23f194a38144de894508e239c471984171d8a104c726445f86ea0ddc35086af06e60abc057908707da17542de91df0afe117c91f855d0756479c386445f8a763a3c546423f8a020abc1e7837706e6004c35086af010e046408482c90a062a4408a8517062e0e9c11f8099013a115c22f8eef247e421c1f688a123be0ce2280c2af079e0ddc1b980130d421abc043811902120b242818a9102be0dd408a8517062e14043268ae9244e08fc205845708be226c44383ed231119361ba837706e6193455e84ad0922123c5114abd889e114c22a855b0baa190c511c63d249919361ba837301b226f405785d5089e114c22a855b0c8618f45118e711cbe1934739423f874e489c11f4a9187b20f7c22890870b79289e06b9245019d27269038e348a030ea491d408780260f3c1b98375062e3bdc11081651e1e021c7f580af019a113c22a85d50c7e120e736847f9cf2195c7324087862e0f3c00985150a063c3c1ba80871e1e3bdc1e883a90b6615742038a231c65021e009912d062e3bdc110816508fe120c1e785170a2a140c065837506be051415b8087092212b422a864515d218fa241c48d2155021e1dc8501152232e40208a270ece120c04389c919812a460828483144f3394658895119e5120e1ea876719ca33cc2d68cf107a2120c1d48f848a0300f42808a9103263f3c5134a91807a35f467e8d671f9e2542280c89d0eb21d7c75187910a02289e6858de512a23732280c1f303d606bc513855d1a5239cc4a88e4c88ff004c18b8ef70b5a4942203d25919b504168ca8cc11972061c666408d8db23b02009c013023204d426183cf06e60c5c0a290f509f20594284808d03f63fb4203847f020a300c0ab83a90aba2a346bc447f9fda2fa40ab83a90aba2a3467741059fda0adc0828c1702ae0ea42ae8a8d1bc1041601c819322c20412203c3cf06e6004c08c90f5026a0c5c0b2808d044e07d40fd8fed1dba3f44049850909f21a8c920837506be251405780cd018e136c227845314de2cbc203856308fe14046bd8de31b3e393c7cc8d2a8a03140432b8dd68a032a346bc8e4d1a523e646ce447f951a38ca20bd0e901ad004e789815f00250fc6065808e8027004c20b83cf1e260b24927924106e60c5c1f8920724ae335c633825315790fc620b83cf1e260424927837306ea0d7c537890707e233346588cc103622a421f8c3cf1e2604541b98375015e11c406b4013882e1404789811507e20f3c1648109249e0dcc1ba831719b602bc228815f191e37d40098253157a08ec13344178a023c4c08a83f1079e0b24927924106e60dd41af9255015e114c238907b082e38d432b8e2c882f02bc2388145240e362c7038de31cc2367c69580430362105c0af8ca6882f11fc20b4d8b828a163c6d68dff1b16344423f81b102be321c01b8417882e30ea92accf119b6163c66b4f13862e43d41e7837306ea0d7c1bb92550d2e145428182d707a23f441d483ab02f615745468f131b3a37840c38d78a4ab43d428085f2a2671a1c365830f0e2644ca927c501249e495487a85f2a4b335840c98dc2a4ab0f3c18b82c924ae49526f6cded1bc5495e0488f20a4ab140492785f2a4a705a46d15251811e0352864c6cb0662432491c524f879e493c18b81650a06145404f837306ea0d7c1bb923b07520eac483855d151a48fc789524f8d2e1abc1e7837306ea0d7c1bb83170a2a) (q (ReplayFast.packedGroup 6 0x482c4208f07058202441018266823718747b1410d977e2e641a1811117821cd45098155170e0d145bc810d037a2ab409481dd0ee203b408d8f25175d06f60888bc1142605545c3834516f23c245718ed905c60b940608294821b3c24571869d055e284c5df898112fe413c89c82d517720874108811b021a1e8401788490efe0a7c5b08243037a2ab41d9916b0a3d06f618581bc82ab0d0c0888bc10e6a1b5485a8aad04ae2de4784815515c5095e0888bc1068641140ee88490efe424c7ce8bae82230d0c185872b06aa0d4c1a48a6916f22e1c0888a1302aa2b8c18a8eef042e046c7748baf0cc612bc19e8849155a1dfc0de415586860c2c0aa8bb90d42087c16c811b175e12bc424877f053e2d8435c8aad037b04a40ee8f0c82ab0d0c3d0883f0f16055417282e3053e2d8435c8aad07a60e6409481dd02ce06f4058829482ab1e84424877f1db20d0c18586b9075a2ab419d812903ba198c16d4111855e26044bf83170222288c8278eef040608741088bb915c604c43d08165108e01ec3cf862b04ae2eec5b083ad1805008e5cc864d16f20554591802306861dec5e08355069229a45c3811112620a143318ae3053e40b45b0477ba12a3c245348ae3068e29b2011cb230c9a2de45df8b99176e1cdc01183811c41008e5918bbf0c9a2de401188410ff22e645db8737178219fc710836711ba2e1a0aac15515c60a945cc46b98c821ae45e0835514d105563268b7902aa085c59142db9e1a0b520aac64d16f20c545db8b99142607a45df802310961f64424877f0e6e0c2c0aa83431dd21a8c2914155878e0b6c1cb815516c201ec48d402397322edc39b80228c9b2efc5db8b990e6e41145cc8bb7177e0c2c342864d10823c1c44480ed1e22284c39b877b1e5b0a945714f13815609f2788c64d0d0a1cdc185904503d221044258f070fb2222484b83c701ee2ab41ca8a69170e1ae4591464d86a60d145918bc1170e19041518b6082eb05d41d7864c9e130e0490746b986da1ae2777c21722113b7e1b983ce94972de45df8a4b177e09c45bc4a4b94962f041a28b871646190476cc29f16c12dc60a68b7094db0a7c5c3864116c1204e35586ad14d90b7e35682df102613a276bcf5f01893b16182913c90d703f407c886a9d4f05a40ed8d84997b222c44982051151192e3258b25197a331a74ec10504f2481c6b08dc3030e363a65ec1871979362e3428f088f8b04a43e24c0f86961a1407b87478e8e427a601c6b3048a0bf25f4c63f048a191259dc4730b72189a598c6030c7d21e657c8e5c8cb70a2443c859b8bf60014000826d1d3a20f22cbc5970cb6166a586c04320e51de618287788097012c7a74b0b961a2c2a0a5c6b50295173e21785cf22152cae35a86b308092ca6246842921192c960c98f10964311bc3134b1f85ce0b8c0ea4b1d81fa222230dc6150c3611aa586cb0d16321c4c58b4b0d8e3e1c6459d4b0b967e2c6c3958b3c95d33ea408f4abd83424472559c1f7054a3a9a54ac46308a209e4549c8210c512a462d889b294fb3fcc76c4a73860e228a51bc43f1295208637686ef136518d611a86351041288e0889116943711b41f5443180de10c404b4869882a21a22a9c4bb0aa614e248dc23904cd228645890d28ac316cc21c85609137434c0dd852901be22368e68766910f123c297846a907711bc2d4883b0c51220e2378ebe8ba301dc2e8840890bf194c8e1915e90af08642f448558f46097a428c063224a020a421d1cb014520ee376867a89970d5c07e84ca8faf076484b477d86161a0c0ee90930efa1afa16ec1e301f21cac3eb82dd1e49203e1d58f428f970e0c78a47c986ea44aa3bdd119040624ea3b8c0ab03591ba65e48e208d931a5c89446b982ea246a18cc69706320b5a0a0c141219d1a9e08883750d2e40ba343c8170f6d197609584b101f6139c3bd81528c9b0dc479644cb8d0e22243dc874910122164265865d0dd118f608f8123059206a22bfc41321f912e62478f4888d30ac415a853321e1119e81c91530ee10c368f68bc91759088621983ee842b21544c1416f878a3b5a0abc4270931045601880a31e96039a084c3bf078a303a049c7a31f29022614491a51099021e2ab83b7027e0ce433884f280270c5c1e7837706be0dd41b980130d42021c0ab808902ca04541648a2707a208fc17883a907563b4c0498925015e0424915867509e64922049c90701b247a421f816f012628f48888a4282df05bc227841708262c745448b23163e2c840ed830c8277190c38640eba2aa1af2049ca3d1482290c51b8a1b148a19fc1ce885e8113055c04380130d420f3c1b9837506be0c5c157863d059208840498089042a0264057845108a60f4480e83a901d605fc09d8518861f00f444183e8842b0c5c11f8215079e18f416480130d420dd41af82af07a20ea41d5830f08d203ae25c846701d5085618b83cf0c7a0b2410a80130d420dcc1ba80890afe1934446901c8c9b0f741ec84da8aff0d7c16486a106ea0abc25c80eb08ce0f4225ec4bd14e629c225ec7330e5a29da233c2f5075205fc26d85370b4d085618b83cf0c7a0b24009822102ae021c1b9837506be085404c80af01260224228845307a2146480e83a92479085618b83cf0c7a0b240ab808700261a841b9837506be0ddc157823f0126022428c86b507a2) (ReplayFast.packedGroup 6 0x118c0108459018a190c3228903035e021c1508d3303d623542b281450bba3d9a326c3df07b639743268903054218c446a895f0d4308f42e9464d87b639743278e5b08c611441ef82831d120a9c4af82530c5e37f44b585ad076a0a6c3114447888e0d8a251c22b19e9111e6f38e65088e02c41158e21032e02943af8791079e0ef444c80d90c9a132c14c83bd00421164251464d87b23994223822b1c42065c05283cf077a036444c875f0f22008422c86571c860a64251c0c5120606bc1508d3311aa128c04a894a8533118c2308451018209ec2d68298888f0f641158ce11cca0f6c674841119a638841e783bd1296111406c43638456035214cc6230c82463a115c4471cca118c228801904560d8c14c83cf04f2465c1be862886c708ac1b182791c420ef46f34363819a03241b182a3054a23944668239075b41dc14a43638d7208aa14cc8eb0c9a08ac35c836308c611644da86e712321a8446a82a11206032414c83ad12211a864d78315209e48d2343c0ab069f24d444c834f0696483c48c464d926a23ac1b18e2108c200ac05588990302268c0c58da286c708ac13c88ea84571a1c350822b06c60324350822b1cf21a1c230802b07b6388447580ab0c9a06047f9832912ce3cac8328e528c9b1bdc350822b0d0e388447580ab0c9a23541a783d3075a0a84481464d8d4208ac34386bb1c4223ac10b89190dce24d41a6864c8dcf38840558461005622641ab8a7d12cd1aee350822b0d0e0d8e13988ea8457118c2308451005a00641e7911d04e60dd41b1837d22e608ac18d83d105ea0bac1d586e115211a8673c80cd07320f6c06486a1079e0e5c37386e90ef61e2c12986bb19391e2e230802b119a02ac1b08a6f111605f4469925311711dee18d8f208d430e640668e790d0e0f6c3508dfd1912104c51b46a187320f7c1ec80190056163c475895b015616f444c86a10d3e24644a7812501fa35fa343ce790d0e03341cc84510ef638848f08abd240e379c65583db1ca6104c6bf8da3207234ba3bdc3bd07b637540668c850732104c230802b0192342c832843f0652268c47680ab03011b9e06683990dce46e464446e79c163b2c1cc46bb811231d2343c0cd07320f6c34386bb0dce1ba66fe841319111b9e65582530546313235dce5b082632ba343c3991c1646e473c467fa056253a326c6f712cd1926475834511cd157635982f505f21ac43244447888e0f6c1cc84111ca5111e32984470cae46dc1ec855d1b96390c54a8e21079e19fa2aec55d0c9a46dc3298447152a0f3c71086870cff0ef433f88ea8d73118c22885ad24051a1e82f8dee8abb15743268de70cff46dc3298447152a0f3c710846308c2116401583bd129602ac44c818b1b4639ec0c08ff3136a48d42eb8b308c9b195c73c455d8ca6111c32b91b71cf2118c2288a950c4e0f3c2c38ab311d5111e2318459088d14fe01680190b5a485a265c08f0cae34c2257c3db1ca5111e8618c62878f3f1c705439987b238e21a7c899126a0d3c4b34231801600247508ea304610e5e17388ac86cf466c1a2835314a90d5630184910c890cf62408065037202d47fe8d32846306c422341bd846206f40cb819519710c2e24090fc85b30b6459b871b16690b761448d1c85b71abc28c42d98e421ccc59e42c182462ba4807429fa42a2532142c6cf06fa3e7212bc1d7212508c68c28ccc843b1b5437c4211921e1cac48641bd837a207466c41bda30a33120bbc533093a478a0aac6830d79004e18f8013047e2d82009c01305422b8a009cb230026284c18f85e30bba0f3c1e88bb917760d841b983a90d5608d43da8b8716f22ab441883050f89046e346810d846a486a009c515176e04345bc86a7002629a40998137155a15745d8853f03b63782086c10d02aa2b8c181811b063e143c1e68503175e0d0c5d8868f11123c6c3dc410d82aa2b8c1818515176e0e9c1d483a516c22ab45c382310a1e140c0868baf176221b4356881482ab14545db831f0a1e178c2ee8503175e2ee45dd8bb107a20e9c1d48b61155a36a43da411b8a1e046a094c37d079d046e5d780fd14d20f3c1bc8b2282230af43438e84821b04a40968a130a062ec2011cbbf17320c2c086802302222de408d8bc1070a1cd445180ed0ee1046e0888b79004604345df8b9909c2080c08d8b8706da02ac13d411b8e56138410186cb0dce1834789411180460dfc0868b9902361ba2011c10d00462efc5cc8111178205545bc872b0cfe0c2c35d872b0cfe29a4185884110961fe43ec87d7155a05dc5098509175e3a6491c86c7170e0d9c7fc41778e560c2c42587d90fae2ab4424877f130225fc0f182dd078e2ebc1c98397072a1a8c27a8b61170e2ec41b3914507a603b40bb82d905aa087410882e5005e02f415f4155977e008c0868a6902222f045cc872b061605542658bae82ab1cac33f904506162104783888901ee1424509411194d204340118bbf173205540888bae82ab1cd418586830d7621047838b1d02a9044618585091426078c088815596f2046e7848f2c8223142427a8a13176204ac6c5410d97322efc0868a6902222f041a38b870c822d841a88b791e120a7c571410d977e2e640888bc106860c2c39a810d212a2de41a28b870c821b545b0811b1772292c571920b107e20ac3da8771177603b411e83210616))) (q (q (ReplayFast.packedGroup 6 0x21c1ec8459022e084438982dd0d5e1a443e985930a0e13dc285908d185620844d9811b0d9e128c343873911b51a1e1ec84590bba2cc435c88308b271f4c35786870b2623642f385dd12de263439c83f7130e13f44c247d38d221abc157882113661b3c3e7872311c51f3e4cc87ce8b271abc362869107b211642c985dd0f9e1f4c3fb89b30d9e2cc41df88318ca238523fbc3bf18451f4e11c83d9104209d41758c2b04ce1f1606582948d0f0f641ed8c2910421a1a35cc343068a1a1c49b893d07ee24e22c9c6af003200ac468873911b61454432812301f60efc1ec8d5b17f6208216ec7130422045c306808708c611441ef83db0d720b7474583b50c4e17ac2f4908f1e121cd429d89b7138224b439c85790d1a26a42c98ea90a9a208c463899f1db6141487b899085bb0b74395c363010d1ae616e808706c6084408b83d907ba1ac41da86cf211e1ae4403471385ba23ac16e88d5010e0f6422c83db0e260d8c4b585e70bba1c844a58b3112be255c31784fd1c520fdc4a9471385ba084446a8f09123218744ad868d022e18341ef83d907b61ac474583b50d9e257c84785790b261fdc420909f12c61a444d986b99cfa30aa108c2dd010e1ae4108468787b20f6c1df8e1084230b7404388d50e5e238208bc2dd022e235415188ce82371b54740411785ba021c08d811712061c4c34382108e27021c39189130d62118c22c882105d60a6c32187350bba243208bc11b05ba021c23183d908b2045c38983630d5e2084322828b18611c4e1ec802108b21ac43898821018a0a245f9471388c60f6422c86b10796208432182ed106230aa1e5c3b70535045e16e808707b2008422c83cb0d0e1e2c06287130e56272c39b871f135a045c4e9472b810e1f143958719022e273a389c08712ce258c389872912d6045c4ab411b85ba021c08d86b985321a1e23184510bc6188a324c2891a31046e04382dd02360ac44da87d30daa0bd44d9869106c5046e08d89af010e0b7435c83d90d0e19246db8815878a23aa324c649077e24d2343c0870d0e021c1ec8815120619641448e190192345240ac08707b2212a343c3bf0d0d1ae613d87cf11d61cd447d411b85ba021c35c881504c6036408d80ce90f31cd4457411b88c616b42288627241e096c101860d07b2008422c80c51062046c43bc3bf10970f146db411b9232240c4ad811b12bd20c61ef845907b6174c2ef90631d52423240ac5ad08c6114431142dd85ba0f3a1e5c46308a2116432185d90c450b7641882dd079620541b0831b08c6118422883dd07a20bac1d586e1088d20c616e831b103b0bd41e8481588c6114431443cb85ba0c6c1e583d08f9f118c22885e30c4d0f2e17a82eb0fad0b761e588e3102a0f64010845907a20e9c1d49063119e031431982dc879720543e783ab07960dec46648158f9e1f6617482e10faf20841e747cf810e2384393871511be23e447147a18f4223823e2c72b0e6226a23d0c72711bd04ee11c813a8f3f1ac436789b28f170a2c16e42118422240a374c90d0e4e243a373c0871e2a403c3678362879b118c230831f239e0f32257c4af13521c9c4d646bb91661c9c45744af8e5a1ccc4e544a392461c94499436386c61c8c39a89ce87331c8c39789d286c725ac38d896285330a644b3872712c50a6639a872f139508ae39a89a8810f0e6414c84af010e104c6554087810e23b414c822b24950a661ed8e5307320d8c22084a30196114425c82988997121432d4363845633d41ec8e391bce132c71081971cca021c231845108223fc42c38627011e0d8a265cde7045633d47328399082200f426591b7010e118c2288c5d0d76368c0c48ff71fe234bc2c3862707e1132e1ec8e391cca021c2318451082235fc0c988771fe2161c31384ca8d770064015815f033a0cd47f189b28c9b0c6c11f4087894612bc32683991fde1d743f08087098647c488084131956032c73240878d7612bc3268de707323fbc3ae87e1007a021c231845118b631746bf907519560fc406588211cca10443e783e68d770e6401e8fef0eba1d4425780190056021c574814521da32ac00c802b010e057c574464d87b6394c6978fe90731111e4038622853334bc6f38e7503d7019490940878946111c1e780871c42114422c8299077a065c44c864d019607ac46a8095095a1aec7f787610f620a9c1418d2f1c42116422884ad0aca065c7f7875f0f2234cc0d787591d4608ac231846100ca484c4a884b9231e3d0473f46bb8aca38841ec8d1f067a15cc71f41eb888e0f3c710808705320ef432680cb032e0f6415081eb1a3e3ee475541eb8496114400c802108b23fbc3af8791088607ac256464d879e388414c83bd032e08ac22883d908b2033c21f894b095a159435d875f0c9a1e440f9807d19551aee8828fef192519361de802108b21d843af87b10f220a9c8108d3285330f646e58299190a104c08a82a5146d0a661ec8dcb007a032c7eb8d0a810f0f6c1158ce907b238ac0438d2310f2111c1ed822b19d20f64715803d1baa38840cb80a7077a021c0678d230ebe1e443b087b121b20f6c6ea8451003200841258443229607ae04b85652229021e22383db045633a41ec8e2b007a37547108197014e0f3c1de88990ebe1e443b087b1019632743268087053209fa043c3db1baa0ef41158ce9032e) (ReplayFast.packedGroup 6 0x47c36446958c96021c38a89668d0f264c1f189ba8c970ee432582998532021a325c64b1046192c08b80871376223c288897d07c6141c4c9464b8e5e021a2f0c981137e0f8c4cb459386da26d2251c3b71d290e661f189a685bb21ac49080f710e9045e04383d90946164c2f086950732192c08b82dd0d0e3584283884a8d0f021c08b86870b26192c1cc8719125e1bcc41888808de717840438695022e128c28a82dc8d0f164c2f0864b0732128c1ec89191ac203dc07e886f0a1e253a16ec2dd12d6259c38b895686f31c74390896a822f1784348864b0732164c0c284a3022e118c22884590dee1bc44e286d506f20e1a325c3990bc2164c0c2801900561cda1ccc5e10b2606142518117010e118422883d9003200ac1cc86f303021bdc1c080af0c961a1c38988eb0e4a23ca389c019005614543e24399810e1a541cc85e10d5e0abc34b89b30d2a164c0c284a3022e021c231845107b211644b589670e2e255c3898e35138a1b9470946958bc2164c0c284a3010e11841ef83dd0056228c41489670d2a1a5c77581810e261cb44ab46958bc2164c0c2801900561a5439bd14702491a5625188a3105224644b385e10b26061408b808707be0f641ee921f07163bac34a8737129d228e2f081170fed20c607b8830911f1cbc39c89ac91170c6488e86c88e2717842c9818508a2006401585150a0e047c18c86c9223a1c4a413c3cd09b5178604384a30bc20a6220ec4610056060420e817c8bc3209c2f081170946021c37b83810d0e1c7c4754687855e1a743cf8381120117864458593030a006401581250d36128c08b80870de20f3436786870bc2255a445c593030a045c230845107b2006401586f7080e02bc1b7818106f1212e4cb80fd12651bce34e86d506d61bca413c0870b26128c4b18827030a045c1ec83dd0dee212c34d84db11160f32425c1170dee164c425888b870223ea425c991030a0064015892d024a03f4418c3d91ac1209e39c89a88e6f03f46b0471d8e721c8c4d8422b8e7208aa343c68713621c7c4d446878e6e1c944e745e18e3a25aa2c9c5e11052128c2c98967022e1bdc1c288ea8b270f6404381170b2637d4413921f0946212c3ec895b0d0e20c446a46878bba179c4af894b0e5a1a1a425c0870dc6128c14c4831840a23ac1bf89188b27021c37184a30532021c08b882707b2487c37184a30e5a255c27e89530b260dfc47545938946021c01680191062164c4a585e7045120c601680190d720fdc11485dd12bd20a604383d9078a370a413c3d907b638923ecc3df07b21f62411c5e3054a23823ecc6930b791cc61ef83d90b7a178c8b945e18946045c04388990fb222bc2f087310e4a22cc45b87f78d223b922f0c4a31132021c2f0872f116517862f088930fb222bc452851500560064283811f0d920e0444745e1914a1f6445783d900320f7401582b70fee218c08e882311661a4426d85e090470adc3ec88af0946226408b808707be0f641ee86e30e32487c45b838b1dd61a542f047f78fb2145445747d9894622643e9c735010d1f16283811e8e270f6432546e7874e360a35dc43f0971178644f80fb1ac1128e08b808708c20f6400c802b079e128c890837306c20dec0c085e107a20c7c18e86bb023a19546e38d93030e358a2f0c46307b2008422c83a707560ea432280c50f16244c38a890e8947045c043846307be0f64010845907b6128c1e882f1074e0eac1d48645018a1e2c2e98913121618bc32a8e4089470f3c18e83130bc2114400c837d015e128a2f0c087063e165e47e872711f505a60b481d71b09128e1ec801900560df4447811d080d10762a8870e879b0064015811d0a1204921bcc45107b20f6c3258e9d223a37d468c8e25011238d2108c3a71e0208fa08bc21106f20c7c2f0846308a2045c31185a906f2084418f86af0c5211844d983cd06c210721bcc46308a2045c31185a90422021c1ee83790dce128c2cb88068947128c1e746e78422178617583d08b2f118c1ec845905ea0be48618c33052e0a2c37444a388c61144314836108c2107678786e086f3118c22886290422021c1ec801908b200ac17482e1063a0c4c4d983cf06f209e44e2811d0c961aea08bc211083a1f641088117054208fc472441d84220d5e1bd83ce843f1a6c26d42118946045c125808707b2087c1ab821106c61ac414c82a10ca2208430e89030b7630c2108c6af043e0d5c13a84a3022e0f641508903083a208410882eb05da1f14615441d8946087c1ab8275022e092c043846308a20f6400c802107b6259c311872d0b2617844ab86b90a2a37cc04b825319190d5e25188ea843f128c475835704f61074389846308a2087c311441d8e26128c08b860d010e0f7c1ed861d12b60a8432886590dce240c1018597104620a441587f3104e257c745836312d6176c390894b12ae107428a807d10dd1c4e08b824b023609ec1abc4a3022e021c231845107b20f6c13b82a1120602ac44c86e712321c4c31189670b260d5c35c8e108e2711841ec802b0c3a19047f9895b126a08146c446e7810e403c37382988d73259c04382990baa1cb44af868792ae0fdc27e89528b27252c2f0829889470a9408b42dd85ba274c39289ac85bb1cc438c89b084230f641088821179e094c60e4211979a094c60d411b805a00642d68228822f)) (q (ReplayFast.packedGroup 6 0x195462443738f9e00b435e869106e61abc23083df07ba00ac33d879f0daa06043e984e302a7054c3ec44e3810e00b427186c986f2141c3eb44e3805a1a440b18451003200ac1bd80af0d92049427147d782c619fc39185e08fa71af437b87cf8f9e021c230801910e646dc608917f18120f1444c818b031238648cb8be08f9f021c01686bd0d220dcc357816308c20f7c00c83dd00560f6c33d879f10421b540c087cf06f21454283811d0fa613a416e84111acd1f4e44c8723116d1f3e35787d68f8b118c2288459020a27140de46c987b200641ee802b0a1e21d235ec69700590dce01683730d2f1a5429fc8f90c950dce01683730b2e0fc615786af1042403c3e7853f01b10dce34b837307e203521b9c02d06e61af436487cf00423b8a35ec02d0d5e0abc231845115250dce01686af055e1af441083728d7b008436489991dc51a5e00c8451015e00b40108697012e2664784837386e6192a34bc451005a057c44544e99dda38620cfc19f232d0f3615288ea82a7023c228925101ae4474139826309d100b61e6815307be0f6400c802108b2021c34a869906c621cc016864d06360f441e782f507520df41bd8821018a289c13185bc805b054c043836310e60f3404383630d2a35ac1e7869907be0f64016801906f60ddc4108efc89d30e0c8b944db916e22bc38f889889470a3401e8fe6879b054c395815308c611642f983cd0c9a191222fc86b1062273a1e6c5f30f8a17a20a9c45f02a6192c787864b063617ca142cf590be5054e22f86b108c611441ec83dd0d9e153414281530d36433437a83cd09b5054e043815308be1cd4447428582a60ee4115808682a71ac4367854d08be058c2518153124e24641f18921050a13a404342858d361ac4367854d07b20f7414288268a9b0f7c1ee887e89d31ccc49144a388be223c4b1884b075622420a9c6cf08be058c0a9884b0cfe0eac0438733073242a425144e3820a1a5a251ceb10a3d054e18386850cd20bac1708163010e0f440a9445f89461f4c44081630946117c1cd86b10d9e204434c89190d0a0c1c043815385d61b3c1ec83dd04560ce4754854d0a7622f44a9812d0d7a138c41f8849129e3b6c3bf84e909b6142420980ed02a621ba440c8a308bd21ce17588908947117c1cd82eb05c2128c1e8896289471a641ef83d9054a237c44388fa88bf21cc257845f0c950246048911a88bf004c4e583cf00260eac15b846308a20d0c0b4862911023a3c251845f119122061ec91df22e609841e8445f860e118c1ef853b0a9a26840968f1f09c6080c4c9869f08bd05a600983ab22420d847588397116610744a1888102d2428c46444af895e021a439c013125e192c1898f0e8ef3004c47e4697913e0f8c454439b8d321e7a0b1c6971296058c1cd89728d2f22e41e7837b11d918d6057925082c7058c4bd863513021c6c0434635915a058c4bd80870e6a1d144a541638aca18d44c080130a0e1a5c4be851502c518d645685dd12ee1aac191801312fa145443980870bc613f4391897512e2252c095864d1e760f44482891d072608d431a82a90ef122b645688b9802625f2456c8ad12f6235c2b28515010e141c34b816313021c8c4a5831f047e0a844824163810e21cc348845100321e7c15782eb02c62474847865901f61aec5ff48ad8d6e17cc04380130e6a1c6c4be894b1302228e34c83ab0f3e224617083d0911f26444bd83e3136d221e10c91ac879b22441e6487f855e1a7433d471d8d9e3a021cdc739010d0e561cd8395128d08ae11589570e66258a1bcc3790e3a255a43ac11d09b521ae390871b1351212e34d879e90631c6c39989b08e631a1439848298fce43f2411c125020920461ef83dd055e46323e2c3df07b61a82398c30721c64112325c64b0026259a34ac0130d2a274a1bcc56506f11a4e34987308463062411847a1806e43b23cbc68f16391dde1ee88868d7f0c1435f408d8d62023239bc30511891c663918bc88b9f00f41f34311892e173a0aac31102a91c4e248908c8dd301348cf443785221dda025c4370095174624b85d08d730eac14d40138dc6004a105c033041503c63cb80f08bef17dc87f465d9ad63d4a137c18704dd0a660e2857480271ae4043801305321c4c3744597811e035a14cc0130532021c34a865d07560f44189892d063a21fc1e78343072e00ac2cb912106c222bc4a080f70d963b143d984c90662231c0608a6e8e27004c14c80870d2a19741d583d106360a843d046b98e4e021a32ec727139d171633184da80271714288801286bf23dc46640138b8a141c14c8695022e1ae41af80130bc2265c49985e30baa13f428a88e3138e269444283030cb91ae647c82988b8b0a6418f8695010e3c3c38943998732261a273c1bb1b090a6614c864b022e021c39689570a0e13f428a8511129e254c437894b07c612c4095895b0bc6175435c88d512be139c1198811105e19442e247138e5a26c2370c4131c9d1a5604386950dc11bce17882e507a11b8638d871513951a5637e80870d2a1b8428386f306be1c4c497811709fa144428a89a112fa22041f183051376178c2ea88e10cba270a1afc507055e0d7a389c715010d197603e83f70cb91bce38a89928dc31c5439089ac8d2f25cc283896e86bf1abc2318461003200ac28a869713661b841d2835f2136) (ReplayFast.packedGroup 6 0x42e009810a87e3004c4aa43df80261c021eec01320110f6e0098eb687b3004c235402f802600ba1e6c43b1f890e6e8db84a1204e266a1ccc27521f50e563ad87a310850de610380d486e7007c8c0420780d20da20b9c8b11f85002e144800a81eb081c07a865e80170cac29481bb1fca1d9c3c187a3001605ca1b1c3e523920f9a1afc0450336038c0af8d9b163e3f72005c00b04d50cfe36f833e86a34844598434f8d6630e21a5c18f11350d1e1d5908e8663409c76b4315849e217a184c603093e2cc4321871d052216ec88d851c860719646f342dd8f96089216dc6670a710b5e3948ae085a7171c59842418a46090429042998d460c5416b4247870244e20ecd1a303c207740ec89e084831a7c25a422b9f1a443476a804b0bb213e4212413d8026038c026902302fa40ec0ea8b1f026604f47f182d3023905a658f901703a9058e18a821b22d9054e0098241048e00ba08dc0131e863aec19c411783a23b5a04ac1891f72476a043c5551e8500b621390e880570494286811c80331ad416d4013822e004c00c864a804311ec7b9907107f900660098019005600843bc402b8056004c257402b91f20062010c169079d006634a80138026006421f802c8033004c04a869100323b9421f815308c200ac37b8f471be23cec349818109c5006634880951dca054c04a801308c60064010845907b6021c1bc84ab0a2a141c27e81630fae17542f187d90c7e025c101811b0e462354437895312be01f43178c9a823725ac4a389a5110a238c4e3839505561ab403e8309025608cc3ce862a812b004c04a84ab005a1abc08d8821079e004c04a84ab005a046c348879f0a0e021c3eb85e30c3a0f34471872311a9046e0098095095600b4283808708c6116417082eb05da39f41e8908f0fae178c2ea861d0c7e0a5c79e40958026116479a4013812a046c0098379010d054e15886d50605004e094811b012a004c22880190056021c22f83790d5e1a441ab88731366142c28b80af023e1f1445b8721114904ee17083c88237004c2888013012a046c09d802b0a260064282811f1e661caa09dc095010e004c288811b08c2116427d85750ac61f241b1411b8026144c04a846100321164015811b02a6144428284fb0246021c2ba856302760df41b1413b834e071406b411b8026144c04a822b069e04ec36a8505113e224c44c88630d1e046c35f8f071082144445784db208904ee009802b0032047428282dd069e1b5411580950276021c288834706960f146a4413b87b2004c0158019023a141416e834f0daa1b1c14c822b0aca02541ed8511010e0d1c198834b02760f146a18d47070e3a744028d0a8697258c48c893510de1a0c183834b0f761afa198c35112c6246449a886f0d060d2c19891430d7d0d4609d8a0106a21c7c499877d11090d4649689410d1e22248a18330869f004c00c802b069e144c08e850506a20b748db8bfe86a300ac00c811d113e224c43191b701f62ffa1a7c22b012a0c0c3954347932e264438f894e85331184015818105320dbc7f9429988a200640578461005605f414c80d486071abc34889b284570d5c439822b079e208416fc2e9103908ae22880190c6905d61a186f68277046c44983471229046e1a883451129042634886f0812b004c22285970026118c22881090bbe02542f285e70c4e046c0ba83030d62021c367846308b220842a680190056048c117813b05c60c6c386822b0c86107432086591c323bb443c834e827704ec13b80d88277118c22c826720ee04ea0bac24b07b60b8417691b7186a2f441338277022a2f8208dc0130212118c22885e50c4e025420784c31096431c17082ed236e2f8413b82668213004c0ba84450026143442591b707b630d435886cf0a9a046c08483df07ba1a6c7758bd105be142c7e3825306be2f8446988d110ca237c0558305181e32f20bac01302ea145c181c513010e3cdc11542df873618748db8bd104a623320bac6b10d9e153400c802b024605d41cd861d236e2ffc47788e701f6219a0bac1750cb2021a0bac1750d621b3c2a6835f00560064091822f197a0b746b8422f870a1dc20bac6b10d9e153408d80870cb237fa0a9c445002504268db8c1e802700b434b837302520dcc084802d0d22118c228801302a61b3c78141538026021c364802c80270dcc0848013010e00b40b180190042178c2ea809702a608bc1bc850702e908be348853f0f3d05d6362808706f213f40ba4153810e1abc0a9853f104105d62308459010e0de42ba856302ea14ec34886af003200ac37a86f70ce60fc409181a70382071c17e822f11d60e5439189c7126622144d288e305520c0c09583f705bd04260168385079e0e64084861d0ded0e661c280870a0e3e74367837882130e141e7802d0d22021c0b1867f02121e7c3eb4013810e0dcc01681630a1e004c2f085150d2e187409483990e7219fa2f0c5e100260dcc2318451025218a22f0c02d010e192c34885150a7e1e7c1bc453f902a3042009c3730a7e1c9400986bd0bc1004e016850f00261abc0b183df07ba21cc353867b0d261a4434346bd810e00b432586910d7a1e7a392c0ab24a114fe01686730cc617843cf853e8bc300b428a850f010e0dcc34a85e102a60f3c1bc45e18d2a021c0b185e107321c94094867e86e7021c3e783730d7b))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc02285b9193d011600787871bfe11dc04c8c3f0c06011419e8d9901be0cac2ce85a904c2397c0b98185031e465c70c426184c2138a195c477001e0cac313433d808a003c23b8451033e375c72f8e19032a1d5c19e432b84f20cac70c40f181e201fa2dcc4131a19168e301800f1ae233ac69287871bfe3ecc01f8e2d018e327c2098eb504a61d3c3ca87df1faa00fc23b862704f207dc8ec8e188a570d0c0d640b7893e06bc06080b70a8d146e7ac801522b1146613a82c91ead144633885c4848f091c311447b81ca038c29c443d813a038c0174417a402190a00cc27700310b6e1ef82db0de9105604e85a307b1104670c84b313550e6e1ef86f481cf114419c81c3166600740bd4021806e25641f340198b72220a007c021003200c4051800f01ce16cc010801900c6105423d839a879b180c13a8b3a87371d643ae87e70ea225b487e430984ea3afa00cc0190b75039e184800f0042006410180e70b75086e0c2815f0436384c0af87e3082d086e21d84d512c2146449f821b0a390c0e0a985d28033195c329801883db064c6bd40a1832635f200cc0a100320f3473b40a180320f3400785b32306003c01085111af600e420880a10ebe1e44131843d0b6617bc8db804909420c0c06a843700d245644b482e305262ccc0a2839b035e07b228cc4d502be0482208c19306050f361e6800e85bb06647dd40198612008473584a105ba00647358020803346dc00785ad0822008423d865912523fbc863875909860062286c01521bd12d62f08d3487f30edc5994315911a4142132c4c30a3109768ae864283f304e40ea40b78dfa418a007c00f04ba07e405b86591912039e7f7875d0ea21d643f38411218e1d043458657062a039a12ec1f90cb221a465541f9816e194c23d8411236e24a48638fef1cd61d0426187590cb2161c00cc7e706061594288847b088a006473d8d2f22fa09742f685f30b7e173436283f9204e0e6c26e81f884bb01a4222801904ca0974813839b166640a481884f10a3502de00784b50a5602dc2868e368c37038c091450d801e12d4295800f096a02dc2868fbd0cae39da286c869195112d628680b7816e0c22069c72f03e502de32b80b71f7a438205bc0b7001e195c8db8439096a21a46538bd501a631c225ac4391c0e308468880d38c063c8c23985ab2366026c24f83df07de3e7c00b84b4816f18ac0698065016211ec30d8df521161d647518649016d186e30d8fbd08f6196c703462b81a6144466d8cd71f7a022467846299eb2147230dc84f2115034e25085110162034a16ec2dd1a55179638486448bc335646ab84511aa916ee32c8caa8b231d343d0458ba00a21b22b4c343077a0f3c5664511813e0082195c03f07ae0194049844b0655142e01f90408657063c06f81f706561cfc3c2884482e701940b9416b83620cac0c5816a89f714941ec435d92ca3ad2130c49b04c103d624e91508043003c07a802106b911f632a8cf48043195c01041a39ed64562010c3030346452401042618a62182c1ec40218f0e18b41018dbd00ca38d4208847d1ce24354402802110021ffc0d781b10fbe3a8c6cf8eab0a6608d483e8d7b0082432c8e283e68347068c3c38d2a834745243c389c881eb003c07a84fb22920c0c3298d2d1c6e213475187ff0a223dca07ac00f01ea13ec8a482610ca6068a16ec08f1c69068e10183031ce615a40638ca90346452471b40f5801e03d427d42618c1a1284047921c81eb09848a4860d240e03d2130c261229203d2130c4a104c211dc04742618942031c18191b70a1615942b6808f1956104423d803700c6127413b8feb0b5a189c7ec86250c0e25e416e824b04c2096c04190271c961d32285c0c704060c0c0d1850a8127024c4264563877a09ba2aac23510363c2c2e141a380c6105423d80371ee600846c388010ffe05343ef87e722060f9c0d183fa8a9f057c071819d12c1003e00791d481270a2404987668a9b126c86289788a7f05346fc451d802a41a225ac5c70b0912ce1de91b0801f003c25a84b28a2f0a8457844e38936430c76083d8896b3ef418444b3894203647d983098cb238e2156c8550ecd03d63298e36801f138c184835d0a2e031c23d86591a5e019400787671079003e03280430c5a10441eb87950f461f7c1f383e50b22162c0fb884d0512003c3b48f95055a12cc3f586012172436c84086ab01e90c26271830906bb196467a4309860614fc28e804308ee10441ae8f730cb232ac75a83090e9e09e482d43098aca19640218603082211ec75a874f0e9a1f7c75187e707ce0f9469c915f215a161c26185bf09ba48d41848d2e86bb010c23b86030822200440187cd0fbe1d441f38eb50b0e31e475f923504f21b8c1ae84b48a3b321c6a98037029a14746c3453f8a7e00dc0218c868a7f0c0c28b8659137a104471083bd19563ad43a787df207a26f471086030f9a1f7c1f38587246a1b8c3b98da30dd23bd418b91388a3b15b470545178cb2382a288c56d1cf514363298e0886bb0ef40ca835c8a17194c65444fb8ca633ca271c65309b7196473d44b59d6a322a257c3df0a7111ae32280c12455004e009861a8273004c09c446380263db20a0c0130281118600990528477004c11d4131802604c222fc013229d11660098ec688a3004c7fa44258026153a20ec0130c71) (q (ReplayFast.packedGroup 6 0x16b4184432b8c160caa286c59d1075139e356865e89c7014c31e41118d1a04420a7c14f16e1134635585f688c31adc91240f3813a1182012c2f909a1006e131804900360094079822889a30bd414a834e898f177420b43518c060d42262c4cf1fa5112e332866f0de911263998b94885f11dc901440d81320f621e9c50d217d05060a084f2850f1b9c14342cb85960f3637786a4825f04bc1e683d31cbd0ff61fe8d1b1b8a06c46c843fd80ce34240d98d0281f70c6c07d43b78e5a0eda1f4cf3f0e2e1ca4576412f825e39921e9c56b1bad0f362b685671bc103761e6873901b90f36538873514b90f061528a388333066470c43b78e661ce45d443b38e662ef21b3c36705460a84516436794560a94523435f936a3d741e9434d869a2f0c39a8ba0869b1cbc3968727173d0d2639c872117590cf638a872d17450cee1b38a4d14a20d2452743379e7e29d4572432d876e046a195c53123a10c3626b812085bb070c59942d385a62dec5c442d385a60d4c1a68b8085a72db41a48b72858721ec19b818e850f2fa414a8644850b0edc1d9864484d71a6c77f419999d606646b84251a2ee05f2126d1ed061a1c643938baa82772ed43938bb2825f45f46f3400f825e003c09d8e44825f04ec0974243892e180c2e591fc831f26d47ae833a80ef01dc20b413b84a2063c09d809908ee3dc424b86031ef6172c1268243082d094609d809908ee3dc40c78075049b125c2e58b31081a1b642a94207809a066c49241fd896621dc6e5418f8276125c301809908ee3dc429991fe82db161c49540f18372065c078413b827603620b5c7af054d04ee819813a829310bc7bb4147808e10f209dc12f001e391209cc0ab144104be00786591ca500ee01d8763041a130c78e410384f6189207dc275058503ce74391c7205d03c62b583c0800705cc4a480031f5d039e360851e81bb1ccc53140db878a09ba063c70301de142a05bc2eb0275019e0dc84e6808b116c4078644802712141e287aa801f004c007804519d61e1c6ff80671a4a02dc64f8065001e26e44b28eb51c5902de00784771bae019c6928065090a1e1c6ff89bd1c3220f414481f70ece1e0c3d1816b04d63664194845106bd019e00789bd1c32127c6eb80c7193e019c7d98e2c80cf003c3c38dff04a6018c1de84770c06104c75a874f0eaa1d343ca87cd0f621f9c58682a70b0e0a0c91a86430dc616fc3b983fd1b3212042288e5e808b003c00980451a4a003c7f48fa31c59011600780130136127c0228c9f00c6003c6218c3f01da180c306862d00ce37fc7ba80b71c5a104c7f7811510e2431c3ac875d049e1a2c3f3875123861e8487e83ff0902203205bc47323663b0c1ef84d080cf00c4031800f1f8e38b423980550b560fbc2078916808b003c0098045040e37fa022c00f0406004c61f8c431bae011c034849f0136180c0339191031238646cc833501c600bc81a8b311d5a0112033c00f21161d643fa87610e86080c009804700d2127c04d809f0c06019c071802f206a190c14180b680cf080c007804700d2127c04d8c43187e180c6cc80670506190c83180c5206a04e41db810303a1019e84587591d421d843a18203008e01a424f809b0c063e5422580670c86031481a81af1eaa00ba033c00f1f7a38b401e908b0ec21d0c7ca844b0eb207dc7508203008e01a424f809b188630fc1eb82930522019c39d80db005e40d41008b310cde0116022833880cf003c6218c3f000e05b46eb81b31cbe011603491c702863d62009c00f008a35c40098e2d1f7a327c0338d2501ba37fc1e682dd1c310376242806300720f5c129883d12ca03c43b44067801e004c7168603236611cc22c91bd1bfe026c24f83df1f7a327c03190791ae2310c61f8045013e07dc13d838506de1bbc033853501ce0b4c33d40678072003c1eb8d99164a3eda009c00f008a004c7f48d24802701140078d710072183431683d70026327c03184131f8e028c08a8871218e41bc3ac875d049e1314263814901e61f9c8e1873f202615ec1434013808a003c6b88039187a31046218c3f07ae01a40098d99164a037c44e87610eb21d743d887431d421dd43f08dd70db6397c73283c5236a03746ff810305060a9c1268fb500ce03ea081c069236a111424f86030c86418c06285cd0aa2409c2ab9031028d03ee0fb80df1f2a09ac15385ff0c020cb4128873d01f6040c1f440fb898a131c3fd40dd80d2098c024843722b1004e022800f013e30fc6218d711bae0a146ff894d0ebe1e443ac87f50ec21d0c3cd84450eba064c034849f013600e461e8c410c0618340fb80b70506190c83180c5031e17341db81af038a22ac2c390311cbe0cf417f830f204a083406e91af08b2004c09784c701f6187c4fb87f90dd502de61f8c43050a37fc0fb844500d2127c3018f9504d6112422583290656397c19e81fd0c86418c062818f0b9a1bf41db81af016e175481885490aca45020fec44505260a4481880c103f90cf672f8dd7188630fc22985370a6a201c7ec862304f60dec1c28e650aea15ac1e28a5c865701a429981c509ca060c8d48b330522146a142c6030b5a098c024843700d211148e0818e83fb46a43148182831f127c861899b0c8606fc0e185cd03fa0a12022c00f0b4635c467587871bfe011464f818f137238b20c7c00f0f0e) (ReplayFast.packedGroup 6 0x16242aa417382e617423b7c489006e0f5402e8413109e1d343ee90c107ce092c2c38d6b0bda17cc2df85c70d8243f43f487ed0f861dbc2fa914d016a0f645fc91768ba319546bf45918b7e15fa29fc09f08ff01ec445417382e6491a202d1f70b2105ce435847f07aa01ec21f888b111e05cc202888c82e700dc20981730a7e3612202c471092212b402e807b0162172c2e88b2b1f2610b4202841709fa3dd42fa860b0bd21ff42d88c0b0cf5223e01b843f111e104c29f86551bcd223e2488471095a122402e888d207e174400e85cb092202c47c78f890a4a0ca40c182bf200122366e681bb1ca5222e05880ce90ff104c67241bb829a06e48a68ffd0e0505ce2098485006e037c86981bb02e61d9c7a88c3a90d721fc4358ca684bb10fc12e488799020a7c652488388e21aea43fc86b10cd0c5606f818703620c52435c87f1c6a21ac43f880d11061afa442c3cf0dee2992441c0cd19b521fe435887f1c9e195472948819c9a125c729487f9fd221fa12ec573092212e4229845504b921fe43c80cd08fb11f4678425d80ca121475187e720a23aac0d7828304b9068e13180490bda17cc2e686c5034521e643a86e890a31cfc37b83cf10a23bea43ac6550dbd04e609c8a86892f06e48d7442d884e17442388099092e172c7c984ef23ea13f42169077052a046c22e486f9d4a41b2435d03310d3329c433c65519552196819868490c73f24107485f83ee412a42ac6551cf50a1e1a382868047008c391871b17290d46007849106a1214e8bb82b102f50cfe8ee833f07b111fe32a847e90a31b9436f481b8bf60a2440d484f890a0f5c3df85f50899212e3338c46908b41747034409886a124423684ad0b9610223d2c1f720e61e948254035892236b401a825310a1210e24880778b9601dc757483d961e0a8c5794821801e11bc30187c9070a188a257c1d913aa2084510418f895e0f620b4c603001e11bc04e849107b214dc22880e30336063c0b440b989123a8c3fa80b90a8e0a0c37e835482d3366c142816890772054702483199522054704409599e6368404a8e50904f406c679429d853a277a050c0a119e50a7641382a5053a275a413c2a313b520860a281e903c5207604e88c30352225a384c70908aa124425482852455205602e881490371224294922f0ff9204637488110d0d20561298965041d204604486828313062434f436186c229aa0f1c9e71546078c512480d8996389215fc2bf227e060a221c44322952016819868690072be46e1480184c62ca4218851524411ffe00087188ff706bc0d881b918f641fc65247f99f761b1a2cdc48b051e166c4ce47e58fae38ca3eccea521151f5e0dc90028b4f14d429b85a51fb110f62d387c080f3027403c843c8fa714cc741916e8bc33ffc7bc446b869e178220fc49f08d504f60cd813c816b122405a4409883e102222dc46508b5006600c800e86131e7c18447cf8f3a2cc23e6c79f212103a629a80e886ab0d5400747c99106003a22cc79f08b11c4e389800e88a31e7c22842418296090209ec09d027914362868b20882b11cc20a4331893a0cc2098c3df0de101e609880788f8b193c6f147af900e2c8235ecaf90d791e7e237800e8f3b1244007478f877a0a9a3b2c03500ba094c3b24409891a102482c801121f11e0e1268aff1c411df656382a5169112860dc84a08ef310d42d58a1a894306c466143cb8796156a0ccc4a103311046250841089d312842744773894246423b8c4a118951d5e2508c428e7f128470c473d89422f8239dc4a117bd1cae2508be28e4b1284676471f8942377238ec4a118c91c662508cca8e2f128465f4571894215c2380c4a11941106e250841a8833128420c46eb894233aa374c4a11cc11b7e2508e648dbb128472f46c9894238ba363c4a11c451afe2508e2c8d7b12846e046b7894235d235ac4a11ae11ab62508c768d57128471846a7894239a2352c4a119451a8e2508e628d4312846eb469f8942366234bc4a11c911a562508c948d271284671468789423912342c4a1193d1a0e2508dfe8cff128466a467189423802337c4a117c9197e2508d268cb3128469243cb87961562329c0b101a9002e0058d8485ab09d416a44db9c66384c0058d8e8943475432984a1001e136a313c627190631f40d88c728caf322c640818b18f5102e35a840a8c97019c4e8463d8cca3c62313c0670c4d16d636e863c8a2711cc2da8fe1082913fe28984ff21d118f636f83d88c7314cc8f246358a3a047223dc53908f612dc08f462fa0663392315c6f7066a1bc2314c26320150c36166830c80030a3424585fd072a214c3b38000829301bc0a4440b8d66102a313cc6b036631a205ac067016910c60248263086103867bf903b01c2075230fc2ef05da01e41f8400180023af2300c1871d3d17fe1be817a8bef35b40718d968bdf17a435085f28bcb053489145e18c860a1477c45c58912196a19ec33d11962e822ddc7e50f1e43aa2cec6590ca216722dcd2090e161b641ec45b781e2065c90245a384a61eaa2cec00f1cc515ee507807d15b50b6e16d83d88adb18142e9440589da10122b3cb8f0e462eda2a9d17702fd152624f82930bc9146e39a8bb286bf47741af445b88b647f2022c4650089053e342814e859716dc16543498e5a0d2219ec72f067909ae358826a8613))) (q (q (ReplayFast.packedGroup 6 0x2d429487670ed21d440b88db11d6a374203cc0130342013403d80b10082035c513849104e615744218078827f03bc013807b002602c409f80d708e210fc8a583cf09661bdc2b281b51c3605840e78e711b3a39d40d886e5154d0586238843f229601340cd9067248a05cc09e81610a2a142429a90c508b614dc77a85cd0b8e19ec8279007059e48da0dac6f709660f3c026805d07aa02c40dc914d0ed61e440f881ef028a06149228173039e48cc553860f0caa1ff46d14173809a038c833813d1fc6431403b845a827f004c02e807b016204fc06b8471157a10b49238e0d06ba395206bc0b101ad04fe00981a1009a017403d80b1229a1da43a880d708e210fc9228abd004a10b403c813f1c9e104c422413f83720f5409f881b1b2901e604c804d0c3e06840718335027a14d422d85cd0b8e40d433d80791fc504fe2098485006e3de443e8b030ed2161c12587eb0b2217b2077c47f004d01060ce906708ca35cc81d81d522ca0bec09f830d098a34da013c013016201040078027137a03340b48173001e004c0588169019a26f432b8ca50132004c4de8603001e11bc24883d90a4a12cc21f80ee82d326f4026820704ee05a20b9cc83001631fa013c04118ce333400980b1004e0f3c2598173039e128445381a9144105ce00784910c0611bc22084b3079e20741ec845b0a4a057c02390c30162010c0c28cef01df1c4c2b281b901723d6a021c53701c6419c7f191770dea15f4311402799de02c407784a1001e110438985650922057c023846f0c06330467a852901721e343c991af030a009c3e6862304ea161c66b81f7161a010c106824b056e18d2013c0270dda11ec1ec40ef82be011c00784910c06430c237809d01c606743f183d9058a3f8c08e906708b645dc2be82470f9101de2e39176808321e423e80cd190203346538077019a004c1ea8ca518f614a40204077819a329c00980b1019a066c0268a27027a149400983d5008332943fd8489001b17ec144800d0f521d9c42e40138026031c0b94013802635840208013036901060b9800f002611bc02080ef097101060098c8f046601dc0098173001e110402090331b7d01060b987130026496404f8040846701dc00992591f75010600981731c66010471c4077802605cc007807701df11046474077802605cc0078077019a323a03bc1730e26004c66e8cc7080e3384020c4fb0f1a125a009c173018e004a01ac2750b4d004e020853f006a01040b9800f08de124430180771976353404c83d9002634f40d880ef048635a2077c037090a104c43e8b030b0e094c2178d548027180c007846f092202641ec8c0500ba430c306862d02ce03bc25a8253048636040098d6880ef00d402081730c06003c24880b100ee09743ee8d67091200dc0338b030c961da43f587510ece1f7c306862d217208cc75a836284bb122401b8603001e1244861846f013a0f6412e82cb1a8e32dc5fe8ecd04a603bc6a842cb8c06003c237849107b2149421f876e84bb01742098d47196e35bc3c383c50b46354201ac0410a7e0c54020817304ba361406f82cb006a180c007846f09220264206403581be003c2378603082637841a588a11b76061488e8034859736146678105114109760208173001e11bc2488603029a09742aa809923fe0b2a18ac315008205cc2028603001e11bc248809d081b0f641218dcc880b180c007846f092202741ec90c3082611343a68c15199a03bc75a8dac862b05cc301800f08de124404e83d90082053412e824305972234726425d801e124430184048083010412e8173001e11bc25c844118f10976020825d18f20b2c6bc8d4b178e34ea165c173001e124422087130aca0c54301846f013a0f6429290c3180235e46a58d7f1ace06e42db8f8d062202e46ae84f509fa45dc3ac82cb2116354a18acd7903d6352a12ec04118f205cc00780cd1971031e73e800e808305cc007846f008215cc25c8c990882325c007846f0972110422884910c0609743ac8c8118f60c544a68525081a319a020c173001e031c317850b0e261594020870320663732381c09f02e6064c4a6875909f640cc72644fb9d461594007846f0922180c0dc906d01720a0c292835507b2027479888fe808301044438007001e11bc2488603190232944a681b902b61d6463d80b9013a13ea317cfe9018f05cc00780c70aaa0334301800f08de124404c83d90486325a2aac0b10c5e033a285c441084e325a063c173001e031c21f871281df09dc2d340c782e61594007806501de03343c380c71d4632947fd8c80818f1e341ea8ca5190232ac6438ffb0372125c063876681df01940778ea319de3fec66640ef87aa1e346778ccd19ea3fec0dc91bf092e1d9c3818cd901de0c242858cd682e71fb4435884f0aaa05cc35f803309de028c3ac825d1c491b1e26586c6909f1554427888302e61afa427c17319b515562aa87ed82e635822aac86b02e606d67198dc3037638e20b9c1730aaa06d20b9c1731af621ac0b987e99ce2378c0dd8e78836b1ba40b9c17303691f762098d66836b06d435a45d1838223d2069c1930bf6184c39680d2836b06d40b9c1730aab21ac03d80b109b31aec23880ce836b05cc43584ef0d0e14ec31686a10826121401b814d09b230ec3a7874d036a1f7c75187e707ce0f947558d070afe) (ReplayFast.packedGroup 6 0x15cc79c843f0922002c04f80130162007c15a82af05de19a401281cd0ab61364023815f23320fc408e84f7011606a4412806701e5009615880b120ce45bc0c281af0f8e30da00fc0b300061aec38485730a9a004c26f843f0162007c26c804702be02d47ba8263034616c485e867b116a1c1448f401f8d761c2422a84530ae63ce42a6849101c6174426c804702be02d46d58f5901260b1c1e7832680070104059800b013e007c15782b105c20bac334867307921be419c80251b1a06a419d8e1b180e000c612402581620bbc17581d505620ad424890670306061423280a50c8a1d641418ea31d5630da00fc0410016007c6c680a50eb23a8c05880c707fa4144712401f8026002c0598041003e38d400580b300260104406801f813e02c400f8f9b1c3a22743ac875f0f22033c012815f1d46027421f849101763aac03682830c1202241a780b8804b057c071843f09223dd413181b71ad602e405d401f813e02c4067815f003e00f4051875f0f221d64013803d01461d7c3c88759013a10fc24880b10c12009403580898c12057c023866709ae1b048d5851f04020502013c02700db124486187e71d4610fc24280651d560a0c32185bf0b8e100405c84dd09ae039a00fc09f0162007c067406b8172009e70b8e531c9a03c46e6401f9eea038c21f849102be098c1b481b71ad601b4035801f0886009c22a82850585007e7ba843f04c635ac071815f036e45dc1b4806b00da007c03d8053007a028c3b088330eb20274248809f0c5a02c425486f701720f3c1ec85f51a6e09fc15f84cf01d20224113883d09fa0e4c2c3841b0be20c3c30987ef0fe618dc42d88491616426408c8b3c8083002c009804101e602c4063819d20cd0106009800b01660104079c80d1c69010624880b10082031e0638dcd013e3fbc3af879101df113c44040c780ca031c6c28fef0eb23a8c7e18de0818f00f47fb81eb1b39019e023809f0592098c314851d0b0e047403384e28177374472a80f11cb502e63f38ea301c6121403290511d5606bc141887b0e1e191422e8d370b7e133c7c080e88083010486180b781c6010419a819d016e0ce431f8be90b8e401c18682510cf62c7c8b584cf01d102de199828502f502ce00580b30d8e1b22059c00b1fd21a1a033c18509861d8a013c43f02960bf4362832f1ecd002e033800f1cfa019c0138013016202cc6e28cc7137a05a40058db68167019c0138013016202dc4de816907fa073c91880ba815b10fc8ce40678162019c05980ad016d02ce0338027016e02cc05c84da81770f3c25981388167370c71a801301620334026819b248a04f42328491002602c402680991c66192464784890372017405985fb065202ec6cd81f5050a07e205ccdc3002611c40668abd017238ec6488df709120174129911f0f5502e60098471157a02c471986491bea469483640b7804e336a033c6bf004f009c063806680f316942174067804e02c4033807900f6136403c807b0b2d01e60588079015b033426c4093a186096417e8f6b08c6054c764824880f3004c03c80930d0a1ba40af8263220e13a4208885080f301e4049c4ef102101e6009907f0382071c058819b20ce126c07980790e021dc422280ad011101e6299801301c6066c0c083290162419c277807920ca1a5203cc49b01e641fc0e081c7088a02b43ab808880cf009c058807900f6136403c8037004e0f5400980ed0e4a1c64395873b09de1a4c242841300ce1c5c0d8903710fa2c0c3b387690b1a162412787df0fd60f942bf8d07096214b426887c280cf004c39284ef0d263e2c33f873d0cde137c23c806707b901e601380790ca6004c05884d902be011c35d87090ae6153421f8be7016a098c049851d217a06a40ae40b582be011c35d870908aa15cc2a6843f093602e417382f709e242f42638f668127004c05884d902be011c35d870908aa15cc2a6843f09363dd4131836901260b2428e801f00da42fc111841706da0e142ea832b17ce0902044c15f00a609647718373217901e60588013004e14cc24d80790ae6136435d843f0a9a174422a8709011202d414080b9055e0ac4334867317b202dc8d040b982be011c7ac90bd0d8a1b0c41240b5808e14cc071809d093614040ce8d7321620ac4231846a81131aec3848455002602c426c849b0a6615cc2e88dab06d2007c03680888127098c16881a28113098c023849b052a09fc3e98d65230211aa03cc4ef002611e438e869307b60de42fa80930cfd019e26b91790dee0b3a013c013004e019c0778603001e11bc248809907b202c40b481cf137a01ec3c3843f085a0f3c22d85bf0b9a01e40448daf23f6373a044c05d091202d43b487eb011101e6301800f08de124404c83d908b626f401b805d096601e4726841323ee049c3a6863b01060a845a44079937a12cc38985650c06003c237849101320f64292807b016212240dc914d01722a7c3b5878d103207c42a3807d0dfa29fc1d6835480cf009c077813f00f601e406b849108e210fc8a5856500ce37820b0c9891109019e6c2805d0912019c29480b50ed21dac3f588190a8e151437e84dd1f26122402e83d50ffa17d431f85bf011315fc6e6407980f201ec00980b101ae1bdc0b0407980f6004c058807901ae11c455e842d02e237a46e780891b5d05c66c2805d0912)) (q (ReplayFast.packedGroup 6 0x29a068ca8115ba078456640b99bca02e403280a501a2109c2468b291b86108c2108011216503466f283e11005031e0058dd2816f000c6e440a58162027c77380a51902029403280b71daa000c0638dd300ca3b5400180d0818f019405b8ed5014a031c0328ed501ad031e57c8dbe816f02dc052800b018e034406380d78946370a068cfe91b91031e00585ab01771f146f240b98b36378a05bc0a51b9902d60018e368167166c71d40a58002002c0c98fbb1ca1019e24b8ffd1ff5019603380650d7a064c0528af90ff10296052806780161c7c03286ab129a1d6475180670d4a3fa434b90470d4e02b6144906c814b25343ac8ea300ce0a3c83686dd208e1a12033c09f01620342032c0a5237a1a8405686850166019403386830d0e400c82381b90db902ce341806709160a3c75c8f82815b002c01c805d015a02cc0c9814d016a19c41298862816b02cc0a680ad0eca1a0a059c00b1f821c7a056c0a50016027c7e2840f202a1ffc38f40a580161ba42cd86a28127167436f408b88de42342d68fa48113015c21e84cd1e9d019e00586a2803f32a4005c0670016003c00f887509de391a005c00f0dd2132c0058067803e000c013c46d0d75007e00f809f0162033c0338003004e007c6f084890111019e00f809f004e019c05880cf000647a40c98d7909123b542d5865b03d9019e0338de1091202c400f809f019e007c001802700ce022676a85ab0cb6378a033c067003e02c40018027013e47a46bc8039011236747fb888b01263932044c09f019e02746288c5308da124476a80890095019e0018027003e47a404580668127012c236814909ea3262033c0931afe019c69d409380720a7c4a680070ebe056c3c884971b45022e00f802703721224001874b014a1f1c3ac875f1d461e447fd805b1102022c24b8caa811712442198b2b013a11b40259061099a134c18891771a7d01b630190c30829010e50d85070be5007e001802723d210cc236801f0116061402180511cce033426684d300da36146f08d4b19020d2c8698dbb0ece465c88e87a31bc6217c6d6408b803e000c01391e90086022c6c280cd1bc2352c44d8c808117000c01384331cce134c266806d800620d404c846d0922305c60a806c8087333400fc003004e47a4236801f0086022c06680b3012601448a687670f4602b423381bb1b4502b60c28d3b031635748cb911d015a217c6a940b398f2061c63d408ba3d20412021c01f0006009c8f4808b019a010c65280939b3a119c6bc40438126010c6bf84671b45024e655806718f5022e6778cc119ea019e24b89490f19007e001802723d2007c033800308da35e4677922d019a386c65291e1029a20ea033c0b1003e06148338003004e47a42198491012603347338835099a019c04585ab015b1fa46bd408b97aa022a033c003019a47a443380670caa35fc0ca8e2080cf000c8f4846d23c219540334093800647a465c8cf50376319c7de80418caa33c200fc003004e0274219846d0922007c0208cef18a63144733883501131334269806d9a6e01ae2d783d88083000c8f4843308da12440208e67106a133403584b301122f545e9806d0117144c653408983724534021876b1afe1e4486e406d8c1a1bdc1e78cab19161b940b0406b80a2067c8f088690086019e6bf8e0b029a2052021d14d0ed61e4424b40418372122465c8cf518ce15ac0a685e0803f009c00f80cd19dd007e01380cd206606e467a8ce5003e46ba013c6a10dba002c01380030372010c03381890081019e26a805501c6019c0c28773024a1cfc34282c9229a1f6434140678372010624480408087002c02181890d3e25243ac90b68087000c0138f9108a6135449f843b02be002c02a80b101c6153c0708123030a058c771805b1f723fea013c6a10dba002c01380430d5a00c47e7914c808706e4244819300831d2c34240278d42002c35a86dd053e0194402400b8016009603d80d68017219434286eb000610ec00189950015007e7fe90508017003c40840038016000c009c0b1013e033a001d0330162000c0078e7d00260bac176867306720a541aa40138006003c73e800b013e004c05880cf008e057c01283cf003e009c0e78d8d035201041fe8e111b7e0ef45104041813e363444e80410ebd009e301800f0922430c237809d01c60f6429b853508b6201c02186230f963c5a00fc00f079e004c058800b013e033c0af80471cfa007c01381cf1b1a06a41fe81fd1441009e007846f0c0612448618e7d0016004c058809d00da0f643ac845b2226010a00fc065090a057c023800f087e11bc30184912186027c0138d8d035222743ac8ea30fce3aac14183550c8616fc2e3840109ba007c770851d07b23f8c08f86d91d2d009e007846f0c0612448618e7d0162027403683d90eb2116c44e81850085009600180271c4a002c00780b10026124473e8603218602dc8ab809f019e00943ac80a4804f000c00784911cfa180c05880130016027c86180b7019e009c01280670ebe113c44e4067813e01063c880ef1b99009e3ac8fee804b019424280b10026003c2488e7d087e11bc30190c3016e057c0238ea30fce3aac14183550c8616fc2e3840109ba007c770851d07b21b6429c8f610cce2ba40568dd8803f17742ec851f0c46133c13540038166000c35d870908a6) (ReplayFast.packedGroup 6 0x39f4055806e8153000c73e80a480f31e7430190c3015201e2055c095023a035c4de811f015602e40b4818b01c1047e29d8169039e26f43ce86030f9a02e407083bd03660a1c54340ab937a02e4055879d137a05a41af853b039e03840d98a1e823b000c05340a5801e029201fca05171e077c54f402188260082003c007224d003601f8253029a415c0064119989e0242010c0630041040634d813081ff180c3e682190c4503ce7cb821f0c4503c600f80ef801e21e2073c34304fd001e0a687990f361bec3aa80ff000e083a000c0011a5503860008d0481bf000465840d7800233f206ac0011a01031e0008cfe8173000468b40b78002348205ac00118e102ce0008c6e8163000468740af800231b2056c0011a5d029e0008d2c814b000432f40958002342a037c0011a51019e0008d1080cb000468c405d8002344a027c00117ed01360008bf480932e9c5cc83e3173900960008658803f002c351400d80660192005c0670006032c32886de800700043288d2e8003012400084710006002c01286bb1ce5000e00f80490912000c00591e9004a38dc04a83d503720034012801f00020124238853b001602c42928529009a368200fc01f0006193c04a401f803e00963278002803f0124000801f00160174027802480bb002c0248001003e387c0ca83bd00ba0334654405d83720534782914c809f11c48f0804e804b36841448024809f002c0668ca9029a20c2024c00300161834241402581be180200fc00b1afa19446bf401995521c84551400380020094066800300323202001c00b0032000c0378ca9003e1f5c652401f809e029200cc00b0032007c8a687670f46017412f8002803f017400c80a50002009400180a7051a1d94778814d0eda1ec400f80ad009235e2056c4710971029e21f802480bb000c012800104a6006402e80a51cfa39cc8a6876d0ed21ec43a8820f029a35f44de8e1f0512007a00cc019012b002c6f240198032000a037c0a70049013e73e80258ca6000c37486a100161a8c0128685009e002c15686a2804b002c351828d0d42094c3b28ef1029a1db435a87b1137a1e3c39f4019855a3bc2001c003012a1ba4329800b0d46009434286a100323acc3a1876d009f413442686dd208e1a1a00cc1f504ee013c2d68f648007025400080a50006033400c80678ca232aa00cc003003219446f3401980de000c778876b0f223fac0c285650ae600643288e74803301740dc80670c8e34cc0a68e21137a35fa001c0031fd606140668ca91bca017473e8e7300ce39ea001c0190005029600580a4814f033400040a59cee194473c400180160004679865119e90256341800119ae381c7d680031c121944705408b8dfe15ac5d1406f84ee004a026c04d033604f40574065829a0402024c9bd1c3500ee134835a803f094c3c7401b8a621b5c1ec4013887e022a002c41307cd0006009803b00360014000401b813e02c406a801f0002006c73e8fe907c2000c7f787591d462be472b80ad1ba5006e00f846f0882057c00d809f00de102c6bb910d014a3e3481a84ed028e2ca42e488370bba13d48cc803904f606a48088120807300e47f0867b0dda188a01cc2cd0799006e00d806f06d2006c00f80b300020f8400180390091006e00083e1000600e4032801b00932be435b401b80ca012400f800107c2000c22082630b5a17cc2f680950d8a1b0413a80d7003600a42c18302812b16b4131844100923b740fd8b211f4e18148b34065803e0194237844100022be41f080031fd2031c05384b91cad019604f8378803f007c01dcaf90001007e00f800107c2000c01d80951b66057c01e843100c9025600083e10006029c739800107c2000c00f803b012a3fbc3ac8ea3017237ec1b4805b016a365c0d88cb4816b007c04a803b00020f8400180b91bf60da402d809f016a3fbc3ac8ea319ce02da05cc09f00020f84001801f007602d47f787591d4600f47fb9051035e132c7078da7016f057c2b9848f0fc61f4a05ac3790ce1029e7f787591d4602b204ac00100760f84001801f02be10c4704403b80020f84001803b0b1e39da01dc01f02be011c00083e10006027c01d80a71fde0c3c74d87610eb2130c00482310f36484c10482b70246038c6d290470129029e01d800107c2000c01e87a51bd500ee125803a80cb3f5c063403b803e057c02380011fde0c3c3b0875d09861e6c3f085cf081e147408f818503ee00ea00fc00115f200161f0800300c90006000800b0d4600147de80b4800b002c002801f1c7a390482384cb1c51007e005803923d235f2002c09f016203542e28005003e47a400080b6803f00e46a28fbd1a9d001629d801f0b8a001401c8d7b1f7a3582002c00b23d238dc8f481b9013e0a3482687670eb61e8c2fe900304da00140538197043637d2052cd770bb2443200fc0a5003e3efc4c180a58d0a029457c801e814b323c01c91e918f1007e00f800b1ce61224144821480cb35f401cc0b1013e033c00580b9129a1d7c3c880a5208e064c01c8e73092e39ea01ccaf9014a0194823822b017200e46fa87e501c100e60529033017200e4823894d0eb23a8c73980ad017103860528065045638da01cc0a500ca02cc01c40d7844e0b5411440b38856200201cc0a5208e18b405c8193014a019401c80b104562be4059878b10de)))) (q (q (q (ReplayFast.packedGroup 6 0x37e21f80df022e02ac0724117800243440658103087e370c52b80e788263732072c0010096032c21f80df0926423452b810300ea00b485d84f913be01f45168a3914c6080c10b8a4f01ce3c7a070c9df00fa28b206fd0d11b86000452b80cb0206104c87385ad1b9a378c32780751d5e379206dcdc70826374206bce51082638da069c46103fe29ea067c0e50b41033608b8000819313fc00040b785ce4062056c0790dd502ae000850523f102a60008533038a0ec409c829a809f060c027817c814f029c5e0871b1779029e38a8727177d02768c5800081370edc1a640958002127c08486cf0c161912044c00105ce0bcc0df8ed680df00040df91a88077000423785370075019e1b285fe80cb2a2458781dd13e5013e1b88fca809703240004047892a0002013cde1004e333400086a1092a37342b98c15182e127c023845308aa11bc09e8de3087e032c2a481031f16045420988711b5a092c2c38437203d011e35d86a0804f000406486a0804b026c0004003895e07640f181e503ce278a000c0010006033c0128e7d00de000c06f846f004e47a4032804f009a01ec023815f029202542488603015a16ec070809d01c60f6422d85350a6e171c40391771e52188a013c04b004a009c02580650112019c06f4089809602240a38103012a035c83a84ef016d0226025802500f605242b984410e260002035c11f0c45019e4418024809704740258001206602aa025c0b70096019403780d7023a02a403381030112000603580008113035c01280cd01be02540c9843f00ca013c248846f0c0602b42dd83c501c202741ec85350a6e03cc3d788070c4608bc1ab90e680cf01ac000800300ce037a035c6550159019e83a8094809701bc012804b016e102401280b7014e08ac067404b8152012c08e80d7099a134c0278d37004a02b424880950ad6019c081808901be009476a804f092211b441c80e1013a01aa044c0cd0049019e05683c5009e0094219846d00c600cc0a680db013a0f6429b808900ce094c03f874f0ea61e543c881f30326037c89d858720e5029e00180a70c9e0002054c0a90049012e06b8025009611b421983eb1cce3d3c02b80df0b0e040c2d58095029a019c056800121161d843af88330f22034a0a4c00b014d051e01281471cfa00020a3c64f014d0156236843500aa0fb20a0caa3155214f4550406180c205ea09fc2e905f2099c6b5413d839223d2081c867020504e60c1801d22d1049e172831b0cb9040e0038ca6818f1a641f9403b8c0e048a007c1c502ee26d431c4007800e00ec00740b5879e06a452e406d87be1e9a01dc03b085202d406790af000d00ee05a8c67190210fc0818e7d009a11bc05a80cf192e32940038cab07ae1204301845900da116c2e383c50a4a323c0638c7b22ee16a436085f30c46092c37180771fde32b464587610eb21ec43e887bf00760a9a091c09b09260f6208fc6030ad9040e17d82e905ea0be433686af1ad63a4c2d68266816b02d4064868481ab104c08a8f6f221d017602e8296818f319c2dd8caa8173124c04d8fb308e61de42d584d30736040a036c06d0167180c249809b08e610cc2d58623143613340c7406d80da00447a6406d892602c4054806c816311cc11084730c06188c3e482dd1f66005402b827b0f9220841b7908f02f603041aa40af88de1ddc22340ab8006033a03bc4510dde01dc1a8405b8926026c25485b8809b02a435d80ab015215cc01380b309de0134334846f0ce61bc4238845508a6123c17582e105620abc23480b107a230bc5f380af0ab63fbc13f827d09ba1d641c587e7034a014c4ae805b017e190c2df8c3717a6104c1ff40b38152114c247867305d61c348bd804d016319a423786730de211c422b82eb05c20acc15882af056a071405e83d1005e02bc13f827d0716014c0d240af85c20bac1e8866908de19cc37882b1055e2bfc1c48c268157032c02640a9809a032c064867905de02a425284f3087e19dc339866905d60b8433682b506720f44055914b0aca02bc0588bd717d62fb45f78bdd17960d5422c83c5018214e442980b317b6104c5c68a9f0a862e62059c60323d241e411791b28163032c0578c1518b619cc17583390cee19a433c866d056a0f146288c55186e2f4c1aa84590f9e120414180c10a72214c2df81851efa1d843ac875f0f621f9c3c882a7131643f2055c2eb0ce60ce406482b109220ad422984550f3e11b43228c2f0182060c05580af8caa316a055cc5f18322fb463085bb181902a662d865118ad02961da811a813344d41a083af018901e604980c9000501767138dda800f002c6544003800602e408e879d08ee026430183d900ba14d429b8079012a047c05580b500ce00cc003405d8152000c08f80ab01da025409180a51fd6161c7ed80b3015e031c02e80b1029a158a059c1cf01da02cc0ca82b9143a03544ee862681ab3b442598a4e816702cc06a8e1b04a6082a091c003015603b40d340a5813211dc08e80030c0648d43ce860305b5000e04a811d04f21f243e686ed0c061e7423b80992186000c05281230eee01344034123824e048c055814d01b5049e08e82790f9a1bbc3e4879d08ee026430183d921860f6c8d391770afa0d42091c11f0169036e03780ad01b60382003c2530572001a08fc003019a0292055c003014a) (ReplayFast.packedGroup 6 0x3752010c0cb002a1844327802113061d043ae8dc90ea204e47b48dbe8043032c0258015198e334401081391991043625484a708de012c0888b8f021a2e543998175172e2c3c73c86111722086413e4175894e04445878111094e0054025846f09522e3c0868b9516921ccc0ba8b93047a3c245b7827f06860e1449d8a7314ae080c07b8091140905d63188235161e3c245b79045107e20ac3da85c3172215dc10c856e821b2d242ee8b930c622c3c0868b970fee2e6439081750f6a178c5c84175905e21841d086cd04fe0dbc5be410d8bba2c3c5c9827d0406085c10c8b6f17221a34308810c8223129c23784550196012c151817503b22d6c579820504fa2bcc1258203042e08645a18b5906021a342bc820702220af432787b30f6e20ac40b85c10b320454679420786860d141a98b4716be1a4410e420595e6215c13e8af282eb129c25482a316ae1ce4237823d0bba2d740ba809113fa07a46f3417595e6080c10b8b4309c224ec0ba8b5e83ff0e1413f41fd8e72146a0fdc77d05420a8c56641f98e721cb45cb41f7941a01f456c41c9941201f4569418989562f120a9c1c910f606240ad815303b105964f882a513d101ee03d816480b301ec02c410380f6099a04bc097020507d613181028197032c081406980d2040a05ac8a7016907c68ad865c80ef01dc0c54127863e049a050c0ed014107ae05983ca836711540d94187830e2732044c2ef011102a60548cfa83cf04743734199811e06620f1c11d17d1077e058908c83b3047432141d5823a18fa0e7c0b30ab1073608e8644839702cc2af40078196001a00dc0b30035072608e90c2838f030c853409780d2025a00bc017058907168bc84f90fc5070e8bb80cc83831a2c031848121fa0fec3df85790a4e139a09cc429027106fe397873514ed023e047900d0319036603d80d8811f1afc049808e831b1bac078807b031905b604786be80b706b40d480530c350056065810300b6094c0df816d002906fe0258cf5009600542d5804080b7016c32a90d11c15016e00a85ab21a2381a012c0250659000602d8000837700942da40a5804a02920abc1570001048e091800081330264000400f801e0002057c025015d01b6012806c8037009400d41b9a14200020dbc025067d063e012818e81eb03d400041b5804a16e20d9c41f000106c61fc800083470094130411b804a046a016c02d0001054e012815283430cc4000419f9d3a00020cdc02504750656012845e831711640004189951e00020c1c8c100010606599800082f300942124177893200020b9d089000105c6813800082d343a40004161a0520002047c08f0001057e8c3800082bb1294000415b915600020a5c98f0001052627280008287050c00041479da6000209fd169000104f6012841c827342bc000410b804a042a09ac02507bd04c60e18000823f3a3400040c5818a000205fc0bf000101ce039800080e301c4000411d893e000208cc02507b10406149800081cb0a44000406980d20002017c025005d030e0e280008183072c00040bd817a000205cc0c1000102de06180008167127400040b18926000203ac07500010186012813080bb009408040558f92180c1bd862280872aec5608729157d005623684331436134c00a8043099a1f0489d91e91daa09f40008025092604c402684ad0a0e0154000813f0bd2171c69b9177024501560d28105147e290452187271cf1010e0008015086611b41f78011097202c4059401580020094249843300ba286c26684d308da0fbc00a87c1227647a40268ed5020612b425c85070a12016c02182990ef604fc2f480b91f423f7c11e83432366063c1c2836f04ce059c0bd806105fe01546f38d7f029a0a740c98cf480ab00042198a1b092611b425685090a0e015405b871b0e462e945058b751706038639b9143213902de05b8b8517562e9c5078b770e6e1a043dd40b78e6a0a8c5b44055800210cc50d849308da12b428380550e461cd453c40438002124c219846d008612b202ec0010866286c2368493095a141c2f98025000211b421983ef0022124c08c80c51436134c25681310972016c28384cd002a1f0489d91e9009a3b5414c877b027e17a402e823d04ce02dc07280e105021e0a08cc00108da10cc50d8493095a141c3e08ed50be641dc7134089a086022208bca29147601f44ec40e58002018406281c301c209f41c69163071d038601285b502f2160433d406180020304122806080bb10cc50d85070be60094000846d0866286c8f4913b034a06b424984d30262141c26683ef00221f040268ed50ef641dc14c827d004a00043598389072216d4062880b00b901560008433143611b402a8a630a0e230202ac43314be286c3e0913b1daa0384340843314ae47a4236810307c20154527909f108e205c3f8841907ea03944ef8c4f09f2142452d914b07ee04645308a2d0ba608142bb859881cb000484f88411e0e0c1c340814d11120d0c51c80b90501015602a8a5681c310cc52b8a1b0f8247a476a810301ca293c02ac05505320382072c4331daa297c50d87c1022e03944ef411780020094236849309a610cc284908d14ba04640988a2d14ca08143948db481cb00040128a5708da037c081849300fa28b483b84b90236299c38d8de680ab04d418b80551dee286a065c0cb0001)) (q (ReplayFast.packedGroup 6 0x6c404380c480df01bc02680af063e23e44748f2f047e079c0c0845d08aa00742ed81830a0e119435786c109fa1652057c06f02fa013435781cf2106062c30185d503aa116c00d80ae839f01bc09c865500de05f400a81cf03a607746e341d38caa074c0ee8dd083a7032c02581dd199a045415281d283bb0f140e9c0b10d7610fc0fd80a5039902067278e3519e2378c0319075006e431c7f78fc7022a21c43ac875d049e1a2c3f38751238643f404083ff090242120e7c655019600540e5ce4f082638d20bec01508de008432a81391c6a1b84065406f80de11bc08bc6550ca239da037c04b01621abc0e982f100de12ac28381170ae6145427e81cb09d605a410883a9074a031400e81cf03e20774890817d02f6041445f82a10e2a29220eec0cb04a6013484386550ca2383a0e7c1cf15861c5456041cf803a012c890817d02f6041451987151461045e0e9806f022e072e05885730a2a06d40e741178956012c0658015016208441d483a5028e031400e8515022e43942c386510395045e1e78edf05920dd40bd8105022d039e0738dc2804f00540138dc283a702c447481bb03a6076e1a4833c83a702c40dd88e90a2a073e0e7872f054a1c8c57741cf8956032c0e6857b0e2a07da0e6cb970e2a2e620e5ccf31c6e035c43841bb8236006c386414182822c6c3978b3e83473114112419f8c06068c0ea857d0f91063e7f0818e83230fa419b418795ae1c6c56d417d803a004416041758cc219ac378415184f201920a0c7150e462c6209bc07900c9017e32a86e880670534019826f0db61e041dd83c3077a1e143a8877500fe061c347805e82670fec2fc84e6825b17240bb412b8ba607c42de85ec82270a0c0a3410b8e4e2852071c397042248a406240df8ca227fc6af40278ae6009a068c24b028a1f6a013c06f08de14ec01380ba80df10fc0c1406580961ba40258874809f04d4084403f8376026200cc01908de012c55a803f03fe28b201fc4a908de115422980cb0096061413f834307022b2401f89eb03ca03dc182804f0242019447882ba80cb0c143dc8f070efe21040a8812b15a213dc0328ad6809f11bc0888d4e807f02f413f838115920d0c05c813300de00fc478804e807f23c401f406f958a0c1c56b87f70a06073456d81cf15a218cc29e8e72809f01ec192804e807f09fc1c08ac90686061407682bb0f723c1c404884104fa00fc0858acf0faa2b44281804f9e3e2b5a01fcb0504262b54897850f15ad0066010846f0196012c00a825500fa0a841298019017205040be4019807e032c129824f0542008403e8255095211bc229804b009e076c54c8019150d013e0658253049e0a84010807d04aa11bc229804b02ea013c09b864113be294c510827f073a0aac1a18381149e3c7c53187f70a06143c5338a5b14b21aa4096858a809f05945438a39212a2bdc027834306e203440d2806f1e3e01ec1928b1681a303b408982bb16221ecc76d8f1f10da2c5c2818b12809f06a40d680e3009d00fe06582530542008403e84a9094e11bc229804b002a03440be80df02ca28e401f9095162e2bdc3998731127603b429540df809611bc150817d02ea114c09b80df04f905f605c817586ce07fc57840d18196094c150802100fa0954237804b002a034405c814193f62bc413f818506860e041b78b41168a050415e82bb0f2e1a340768b4b169e067c5978f9682831ecc783885b108201945a887f70a062d545a687210a7a0e7a068c1850196094c12782a1004201f412a84a9094e11bc229804b002a02c40688019018a2a6400e817d114e3a9c1b78b4481a301f40b2803f162e1ccc0e98849103e15c201fc7f70a06072c0b48a8d1b9e104c6e24019830a19040bf81050322229c0768381007e278c54e8a9b05761ecc783885b1082019455287f70a0600645548141073d00fe7538b6b14060aa415d87b31e0e210401f8b8300cb1ccc822403f8fee140c5c28b7f0d520e8c09687bc804312a42538453009601940fd80b9007e00840688a9f161e04dc3208a5716fa05fc75340d1854a2adc54081370c8228bc0bf8ea7159500fe56e82a5171d008623784a7019600fc032804b002a00841528b971b86378c666861110e10086253846f15c200846f1403f80ca12a4253846f08a6012c01f80d103f239e2068c1fb017203441528b8f153e2c3c0ed813714ad00fe03284a9094e114c065804b0caa07ec05c80d1007e09541528253171e2a7c58781db14ae04dc5cb81750b26463c5be834306fe1b2c1ce8b6f0d120af43d987490992216445d8e9902ce24245c54175953e2e3c0e58b990a8239d209bc641070a463a086c63b0bd100fe086803f13ca0784508410d828a00fc0f481dd1555019623784a7095201940868e7903fa11245c7410d80ca11bc0ba8455094e12a42ee87f703aa39e43288deb078a159c3908b9880cb05d422a846f00ca17743fb81d504090196125846f094e12a408680b9022205d437b80650642032c0a280850e9e1f7c3ad84a9094e012c00a8655130608146708bf117de058401b83e5026e0992088c0cb0096005432a864f1b96334c08a811080cb000c1c2806482eb043425384a903f211bc0ba8e7883f307e4701417581960a0c125804b19ea260c0188174840b193c42a41758ec21d743a1875120d6020a088cdef0272) (ReplayFast.packedGroup 6 0x47bc058802b0036018434885eb009e062421486f30ba5013e05d801b0056014400a800123de013c04580b100c21a4402e884b21de005400091ef01620184348804f00ea01a40b782530caa381a034c0b100d1022e00a800123de02c403086910bd60174027809d10960b9c17285d302d2100c18e80bb000202c4030869102de094c70483c50116193c706404f8162000425584a9009e17ca028c09b00a1023e0268429011d029635986af05be06242f840518166000406c807902da11d4028806100ba031a04ec63d0001026e73e811681033c7c58b40699e5e08fc062402b803600043588cfb0d9e0a6c05486b9027e3eac175801d0022074c02580690cea1994378846f0c0a05e4286846f07020e141b3818300560412034c00105360bc467d813f00ea174c0e9801b1cfa017e00a800123de1fdc2f5401b8002006c67d829b027e0bc4171810300d1006e04381d300be0c8c00d808105d20b840c480010dda1bbc047804b002a021c3288e0919e638dc7e38e50811f04b48ba81688103006c02f832300022f1425480b105ca020403086650ba61954328810a8103005400091ef031217a202fc0870036000408182f705f20bb41788237047a08e40e980b10096017c08b80b100021bbc04086151fc2023c2f381df1cfa141c27e80e90199023e0c48e92810311bc058850d023219d429781c280bf09f431086190c3a1bb437781190b0a45dc33d852f0199006e18d86f30206021a000c0010de60f3c00d831b1e5e021c081864d028e1d1412586550ca20e6403280d9002a017c22e85dd0bbe072c053405f9cb233dc08a8e4080030004049800100bd0116022811e8003032c040804b002a006c1258001199a373408a8dc28103023c058801b00ea003c126813900d706d409f81ba801f17740ab400181960f14000800f0096005432a86510101003e04780cb0162003c00d806b0646178c312908304ea040c17885e703760732035c09b09562e5c3938b948003032c0478015003619540e5809d000208f42ec806a813b0054065865503961f3404e4001802a032c32a81cb081e023c0ef80a5049a17a430b812302f2116c00040a5802a032c00d86550396023c2f19083013b194406b408f8196129c00d84a9013617740bb846f00420054037c6550395011614182a6808721fc66d402581960054073400f8036092c0078045009600940d488a7095211bc0218a0709660442022c00f011e1cfc1df8045033206ac53286e50b3a1ba2022c73f077e023c03c84e9034e221437286e8804b003c00d824b002a032c02581a9114e00940218877096606fc66685dd022a0efc0ab8db8808729743968a64804b15cc012800f0096229c0d480b10086029413f8cf9054628d2021c043077e033a021c00f0096229c0d48a650e2a299a012c06f0956003c02588a70352032c00a80b10036092c07f8001036e09342f184fd0a0e14543128169042e0cec09080df10ee12cc66681151b99003e007804309520092021c0450aea003a012c00f0086009404e40cf8caa3872021c045001e01bc0258043013b0934360800f008a093428384fd01d2006c2ee85e30d5e01bc025804d0162027408c8fe104fe050204ec46523ae45da021c04d01621c3c000811b014a02740d8870705c6119422d801d0022010c2e38153059e06b2037c0cb0162006c037811b01730bc4171810280df012c13d8140808b003c2b980ee801f0114077804b001d011600d81db0e1e0114047818d00f21cfc097816d05a6014423a81631f6101160ed801b0096026c026870f0d620c8c2ee85e70306114c22a804502b632ca022c2f10472076438840438e1e1c2c19c817b003a06c200dc087003601bc02180450e5e1cd4575404580de2b5c3938ad88087006c037809b00de006c12681d3016212a42b980a505420a945a8872716a5006e077843f00860114077801b0ae6247a021c04501de021c03783ab1d6202e425c84a9019e010c069807d0275034e0378ae70e4e2b92067c06f019e1ccc3968aeb00fa286205cc04501de129c35d4045803603bc02286f300de08440a3843f0cb9011607780b9010e21cc16f806f03161f34407845b2242034c022846f210615f40c5804b002a04e42d485d722ee029c227841322ad011605c80ef03161f34022828308de420c2c383cf04ea012c00a83b9010e336c66b825302d62c3205cc117010e03bc316804b002a195405c81391c9d02e671a83f50826020205bc3d50fce00c4209907503823e1a00dc01b010f032c078401b80de006c0128f2f075202e41cb887305be021c25580a7016e07440c88355007617cc093880709da05a20c8c0150caa19440e5810b827239da05bc4a9095612e2043c87305be036403c857502da167c7364025816e15442ba84a90049006e037801b010e1cb405c873305422d9a067c72d0765021e05c808705422d92043c0b90e4e0a845b140438216285a00dc06f032207740f08137075201bc0c880871e5e0c7418980b710e60b7c06c84a7024606ec3018043224209f425e811b00360d840e38105217e033c1e941e180de2b7c16b8adc83bb0ea40438f2f063a0e5c1e7840f03a600540ee80c30e1e0ce483d85110a45077620781d10aae14820e9c13701b103be049887880df04dc03780ef01b2007a077c06f01dd073e18f8f2e815f))) (q (q (ReplayFast.packedGroup 6 0xbc0588011003e089400b800100a21b3c09a80330042003c01240518022007c852801300020424019870b009f06c48474033802e019a017c01310f1007e0098011003e16cc0b6401f8026000434c86f10d9e1b4436981230056175400dc1d5022d005e009809d000205d4425801106fa0ddc1bd8365002e02c4026801b003e00bc34c806d08a612a40bf922b05b2013c2f18ddf01c500be85282250c9a031200fc00106f60ddc00980110d9e1d140d1401b802e0134058800106f60ddc009809d02ea212c0088f2f039e0c6c112869900da1bc4367802a802f00041bd837d002605b44a2818c802700040098377002209d403c801701f64294034818c802f16b40084013812639f40498079002216b413a8013061210fc590860500021bb4377801b0bde141c28a8519009a11bc3578fdf09fa03a40d28105002a005c66691f319b5006e0af808e802f024c21f801104ea004c2d68b210c0a3f6423780cb009a005418480010dde01e410185ef0d5e141c28a84fd1fbe146407484c1020a06947e8824b0bba204c00b8d8f1b8638cc61680331ac1005e44e90e70eb20f143f38de501aa3732008c001003603bc00a804d0096004400b818b0c061bb4377835503aa02fc080801f07020e142e381d5206a078c86280870cf612dc25f802f012a016200fc01f0022006c00b860303aa1f242ea8066803f006c008801706aa040430181d503164314077846f00021bbc376804d06f601544748eb1033e01dc28685d71ec212ec28f40178022006c07780170096000413e801d06fa013c52286910e36290200ec001023a019c348817d00c1004600d80ef002a0004008801d23de1fdc31d8f44803b03bc00880011cfa44c2008c0110d62005c077804b009a006c043811d000200740c580af00e201cc028908f05c6007c03b81a480a3180c0ec86ef031601342e3808c803b004400b80ef0096005400d8087000247bc3fb801d0e8a02e4847802901ba12ac25481790c6e17a2014c3710292069200ec0ef00021fdc00a843f105900460008011109603bc026809d04d61b3c378869d005219f43fb80ed002e006c043811d068600740288385033a017c03d810305c60bfc8478027078a2bdc3a38b1680f70004425804d013a09ac3fb807305ee0bc408f815903a1017e0878091020e066a028c00101ba0484754809100e60312014c00106fa0eac7588120803b0d9c1c2807a8023005c077804d0036021c08e80010316180c0ec80af003a00440388073005204a41c2808b104100a6162801f8d620bf408183ab06cd005e077804d00360004028818b0c061bb437790c500be12dc33d80170b8e076200bc01b01de000400f8051002a062c02f84b708de180c07986ef218a0134376867b00fa18740c291310c76050c2c281610052005a03ec6030b8e075202fc01b00a2062c862801f00021874377860306de0e04077804b009a017c03e835503c6040404c8077020902660c2804d012b401c090407d8316061408e8001015e44c431d8451011a0414582858480bf0614025801d002202f40bd882280a3007c077804b04f9007e0c2801b003e014402f806700fa1f2430185d503a901f600d80ef00ce1abc025804d010e0474000884b013a1bc403080951a6e1b5401080bf01ca07541c382010bba0c640ca807c80bf014400f80ef009a006c00086cf0de21f2402f83512262022e2ec807b80f60a9428b407b955e0a8c55a405f8f92062c00086cf0d6214bc4034051803e0614077804b00360004331869b0d3a1a44377838700a2019c38781b9004e030c00e811f0ae6039431d80030122017a033d1eb16361cd459e4051830a047408280670131007e0c280ef0096006c0008377003e0414028804f0d36048418e806900cf0074008812480a303bc025801f020a0b7c0008377030a013400d818b0f92180c37681e71d62048425b8806809f0b7c026811d0002212c37880611a6e1b3c01581e711d1007e07782df00020d940c2804d003601dc04e801f0d22073c2a9401f8002006c077804d05be0d940c281c700ee0d1c08e802b003e0182015c4a905b1007e0778015000247bc1b28185038e0d1c0b386f305be0ddc02683430cfa1a6c00f815b05fe0c6c18e802b167a2ce45808271158500ae015804f13ea2c1c0708b26809f1e5c3d98f070992210484e89ef02aa2c22015caf515fa03ac84e401f80020d940c281c7068e059c1bb80ef0036021c1a1890700ce007408f818100d2193475882ff0056013c4f68ab115062bec0eb80f9003d013e02789f515722a2c0eb80f7003d013e3cb87b30f7213243bf909d150a095c4f7402b952e2cb458089f9158603f40eb801f84a6350200dc01b0196007a00dc01b1cda024c00dc051087e013c00086ef0dda006c01580a500f619440258015199a372408a808f1ba501ee0ef8651002a00041e2807b1c6e000437786ed0096104c0458ab515860df438d8a29157e028441381cf02ce019c04785f6811700041ab861d030e2b5428383e3159d01ee566837b156d014612986511c11013e04e8015000247bc00d802b014a012c02680b100a2013c25385ed105a1a4404580210136174c74482f705ca0bc4066807d0c5601ea04dc001105a05a4281807d84fa059403e8ab50e462b0a045c6f3039e23a409583a7028d013e04e80150002) (ReplayFast.packedGroup 6 0x1d643ae87410d161f9c3f08589026602da002c00d026e004c00c8037002a005c012801109023fbc08a87590eba092c3f387e10afe39bc0024019802a005c00d815d0042009c00c84fd051600a400e922104960e543d6801e8053094c8458ecf003d002e00580ee804f00b40774007800e0d62012ce7d01dd008e00390d68043077c077400180023162006c00d000238e200fc007054d00760008e0a802f10fc0774015800239e2006c01501dd001e00080070dbd00267f7875d0fc21d4401884130f4204547c380d110e1001e0008007001e0ee42598009001a005c03a815f005a011c27681c51cf20134058846f003a1bbc0c7401d859200fc8dd40178002012c67a80011ca6000406580151c720a9408a400d8002002400784b3000e032c00a8017001a38e41e38e52802f00040258cf50002011c73a802d09ba13b4213815f009a39e4705846f21161d643fa8b29027204b42b280ab09fa39ec01c8487100e00ec6d14009800200240ab85cb002d002600080091ca5006e0008e528033000473d4009800200540658009082638e2004c0cb001a260c3ae87510ec21d0c01882a5010600241519048801b00040258cf4800f001c00680650027000467a400d800201e467a40078002004c00780071cea002e0008d7f008e002a003c0010026003c0038e79001a005e3278e7a801b00046bf81390017032c83a8e52800f000400b8013001e12cc0268d7f18ba064c4a687591d421b6c6d1800b006a0034003400b8002004c0078d7f129a1d743a887610e86064c01e84b30772062c73d800b1d6600340a6800904ea0f0403f40178196004c007801709650036000889d0eba1dd43a88d7f001a382a00bc001030a22743ae87750ea2005c6bf800d829a00342f283e30f11005e000801704ea382a00bc001013e069401d8d7f1c1643ec3778c5d20ea023c72940138002005471c4011800239d2007c0011bcd000e71080018006000425983bf1b75000600b80010006006405886f708de04d479380cb002a003c04f80131b86384c71991050ebe1e443288011003a38da009c0170002000c00c80b10dee11bc09a86f50d223c9c065800f0026386c6f08197220a1d843af87b10f2210fc0ef85f30aca092c0f78115054e06bc0898e4c8027005c0008003003202c437b846f026a1bd43488f27079e112c00d801319f606242f740138032000400186f7002e02c423781351e4e003c0658031002a027c0c587c908b609ec2df80a30eb21d7c3f3879100223734073830a8023000c00c800f013e000405886f708de04d478a8f9d0026080c37a8691079e032c2b581f3028a016c0088a4e8037005c0008003003202c437b846f026a1bd43488f9d1e4e0f3c09c842919f601248f5871b1736008a00bc0170033000400180930ded003e00c800f0002000c37b801b0aca10fc0ef401980320004001800f01621bdc23781351e4e012c00ec27b0f91006e001800f009633342598001003633ec05485730169006e0008003001e02c437b846f026a1bd4348804b199a12cc1e78189003a006c5c7401d8006003c1e7800101621bdc23781350dea1a440c480010006003c05886f708de04d437a86911f3a3c9c0258ccd09660f3c00a865119be012438d8b9a8037003c2558003079e032c0258ccd0966000405886f708de04d437a8691172a1c6c5cc80191e4e336466b82530ad219442f480b919e618dc0bc908e80330004001800f01621bdc23781350dea1a447ce8f151e4e032c0258ccd09660f3c00a801319b60064677856b087e077c2f490e70b7e016c0a280c903e6010c672878d090220a200cc00f002f000c0008e7d0ded004e0c288a7037a014c7794011829e298a007c001000602b437b4003802e004c00882030686000400d8381070a000c084800f00320f145278f1f14c50066009801b02a2010400780010026000c378869b002219540f691791bd9003e00986551bc5000e0098879019600540588001002e04d401080030caa194406d815d1bd5000e1e28013003621e400b80b1000204d401084a709521b3c01280cb002a0e140378169001e140c00180190391006e00b80130002006c34e86f10d9e007c00e8878803f004c008800100361a7437880650d9e00cc00f816d01b2015c2b0843903ea143c04b401f8002004400f801300361a7437886d30da21b3c032838305920dac15781750162048c2548027020a304c044817f026208b2013ca3d0e422912012c4a91789006e008801f214a0004012801b009e33ea00dc013005e004400f8225004e115401585dd0035009e01780170026000405881350212019a012c025002600bc0588011003e089400b800104060d0c0138029026a04241e2808115ed00a6026800108a612a401581b3245607ac19180c104b645aa013c045004a004c017804b009a02c4008801f214a005c04e800102ea212c36787f704d604fc386802709520f1458b87331629009e852813f044a009c028832100523aa42a5813d0189014608681a0808b0094017804b019601340588011003e089412590a5002e00040098175081e12ac253813500ba04240c4806b0362423c0138029028a0c8404281710eaa1ec41e2804480533d5c01483870006030c748402980520694299813c804f089485282370472474c07a8029007e0e1a012c02f004e)) (q (ReplayFast.packedGroup 1 0x19401b8013003a00440058009056e0b24001814b000e005c194802302e606a2000c0050c1a0194007800d0826001424080630002004c4c19075218e) (ReplayFast.packedGroup 0 0x870002001400d815d0409000600680050c1a0004209800f1d96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27220 : (runProg 6 (evenMask 217) (s27220,get4 s27220 0) p27220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h56 h72 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),Z4988,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1791,(R (R Z6210 u46 46) u110 110),Z1791,Z1791⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7544,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z163 u8 8),Z4116,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1147 u88 88),Z5198,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1969 37),(R (R (R Z6787 u46 46) u80 80) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),(R Z7852 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z481,(R Z4368 u22 22),Z481,Z481⟩,⟨(R u27 Z1395 27),(R Z5442 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2258 108),Z7057,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3233⟩,⟨⟨Z669,Z4588,Z669,Z669⟩,⟨Z1544,Z5656,Z1544,Z1544⟩,⟨(R u121 Z2525 121),(R Z7286 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z5062,Z929,Z929⟩,⟨(R u108 Z1846 108),(R (R Z6380 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2799,(R (R (R Z7722 u46 46) u110 110) u128 128),Z2799,Z2799⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4158,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5260,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2011,Z6860,Z2011,Z2011⟩,(R u121 Z2981 121)⟩,⟨⟨Z508,Z4436,Z508,Z508⟩,⟨(R u91 Z1428 91),(R Z5471 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2274 108),(R (R Z7139 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u56 Z3272 56)⟩,⟨⟨Z714,Z4644,Z714,Z714⟩,⟨(R u27 Z1571 27),Z5736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2571 116),(R (R Z7386 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),(R Z5099 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1862 108),(R (R Z6607 u46 46) u110 110),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2854 u120 120),Z7766,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4226,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1331,(R Z5325 u22 22),Z1331,Z1331⟩,⟨Z2112,(R (R Z6926 u46 46) u110 110),Z2112,Z2112⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u91 Z558 91),Z4504,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),Z5510,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R Z7188 u80 80),Z2392,Z2392⟩,Z3322⟩,⟨⟨Z763,Z4700,Z763,Z763⟩,⟨Z1622,Z5788,Z1622,Z1622⟩,⟨(R Z2615 u52 52),(R Z7445 u80 80),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1030 116),Z5143,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),(R Z6706 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R (R Z7805 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4308,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1378 91),Z5380,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,(R Z7000 u128 128),Z2188,Z2188⟩,Z3155⟩,⟨⟨(R u108 Z607 108),Z4542,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1528,Z5550,Z1528,Z1528⟩,⟨Z2433,(R (R Z7251 u46 46) u110 110),Z2433,Z2433⟩,Z3378⟩,⟨⟨Z787,Z4914,Z787,Z787⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R u116 Z2687 116),(R (R (R Z7474 u46 46) u80 80) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z905 u22 22),Z5005,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1814,Z6262,Z1814,Z1814⟩,⟨(R u101 Z2738 101),(R (R Z7555 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z172 72),Z4126,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5212 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1973 37),(R Z6805 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z488,Z4402,Z488,Z488⟩,⟨(R u27 Z1400 27),(R Z5451 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),(R Z7072 u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3257⟩,⟨⟨Z673,Z4598,Z673,Z673⟩,⟨Z1548,Z5691,Z1548,Z1548⟩,⟨Z2547,Z7310,Z2547,Z2547⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z5073 u22 22),Z933,Z933⟩,⟨(R u116 Z1850 116),Z6534,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2803 u120 120),Z7739,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4168,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5267,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u72 Z2052 72),(R (R Z6872 u46 46) u110 110),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z518 27),Z4450,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R Z5478 u22 22),Z1447,Z1447⟩,⟨(R u37 Z2291 37),(R (R Z7158 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3276⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4664,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2578 116),(R Z7396 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5113,Z985,Z985⟩,⟨(R u37 Z1880 37),Z6618,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,Z7774,Z2858,Z2858⟩⟩,⟨⟨(R u72 Z383 72),Z4248,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,Z5341,Z1350,Z1350⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6937 u80 80),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u57 Z3106 57)⟩,⟨⟨Z567,Z4514,Z567,Z567⟩,⟨Z1504,Z5532,Z1504,Z1504⟩,⟨Z2408,(R Z7194 u80 80),Z2408,Z2408⟩,Z3339⟩,⟨⟨Z768,Z4722,Z768,Z768⟩,⟨(R (R Z1653 u80 80) u88 88),Z5872,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u116 Z2623 116),(R Z7451 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1057 21),Z5156,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1903 101),Z6732,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),Z7810,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4326 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z5402,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),(R Z7008 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3181 u46 46)⟩,⟨⟨Z621,Z4550,Z621,Z621⟩,⟨Z1532,Z5585,Z1532,Z1532⟩,⟨Z2444,Z7260,Z2444,Z2444⟩,Z3385⟩,⟨⟨Z796,(R Z4937 u22 22),Z796,Z796⟩,⟨(R Z1737 u38 38),(R (R Z6080 u46 46) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7480 u80 80),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,Z5014,Z914,Z914⟩,⟨Z1819,(R Z6318 u80 80),Z1819,Z1819⟩,⟨(R u56 Z2764 56),Z7688,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u72 Z184 72),Z4138,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,(R Z5216 u22 22),Z1193,Z1193⟩,⟨(R u101 Z1987 101),Z6845,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z497,Z4418,Z497,Z497⟩,⟨(R u27 Z1404 27),(R Z5455 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3262 u128 128)⟩,⟨⟨Z679,Z4612,Z679,Z679⟩,⟨Z1552,Z5711,Z1552,Z1552⟩,⟨Z2561,Z7357,Z2561,Z2561⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z5086,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1854 116),Z6562,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2813 56),Z7746,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z300,Z4182,Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5314 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z6895 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z541 91),Z4466,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,(R Z5485 u22 22),Z1470,Z1470⟩,⟨(R u101 Z2316 101),(R Z7171 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280⟩,⟨⟨Z726,Z4672,Z726,Z726⟩,⟨(R u91 Z1592 91),Z5767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2582 116),(R Z7408 u80 80),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1000 24),Z5125,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1890 101),(R (R Z6654 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R (R Z7785 u46 46) u110 110),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4264,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1354,Z5365,Z1354,Z1354⟩,⟨Z2152,(R Z6944 u80 80),Z2152,Z2152⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z588 u44 44),Z4522,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1512,Z5539,Z1512,Z1512⟩,⟨Z2418,Z7206,Z2418,Z2418⟩,Z3353⟩,⟨⟨(R Z773 u80 80),Z4730,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5998,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2639,(R Z7458 u80 80),Z2639,Z2639⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5175,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1935 101),(R (R Z6742 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2940 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z462,(R Z4342 u22 22),Z462,Z462⟩,⟨(R u91 Z1387 91),(R Z5420 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),(R (R Z7024 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4560,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1536,Z5599,Z1536,Z1536⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z7266 u46 46) u110 110),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3412⟩,⟨⟨(R Z802 u8 8),(R Z4955 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1762,(R Z6100 u128 128),Z1762,Z1762⟩,⟨(R (R u116 Z2698 116) u120 120),Z7512,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6338 u80 80),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2788,(R (R Z7706 u46 46) u110 110),Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4148,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5224,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6853,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z501,Z4428,Z501,Z501⟩,⟨(R u91 Z1424 91),(R Z5462 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),(R (R Z7131 u46 46) u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3268⟩,⟨⟨Z688,Z4622,Z688,Z688⟩,⟨(R u27 Z1559 27),Z5716,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2565 u52 52),(R (R Z7371 u46 46) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),(R Z5091 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6589,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2847,(R (R (R Z7758 u46 46) u110 110) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4192,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,(R Z5318 u22 22),Z1324,Z1324⟩,⟨(R u121 Z2100 121),(R (R Z6911 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u91 Z550 91),Z4484,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),(R Z5498 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2325 u110 110),Z7180,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u56 Z3284 56)⟩,⟨⟨Z733,Z4686,Z733,Z733⟩,⟨Z1606,Z5778,Z1606,Z1606⟩,⟨Z2586,(R Z7435 u80 80),Z2586,Z2586⟩,Z3569⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z1018,Z5139,Z1018,Z1018⟩,⟨(R u101 Z1894 101),(R (R (R Z6669 u46 46) u110 110) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7794,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4280,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨Z2163,(R (R Z6986 u46 46) u110 110),Z2163,Z2163⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z595 108),Z4530,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1521 u22 22),Z5545,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2429,Z7213,Z2429,Z2429⟩,Z3372⟩,⟨⟨Z780,(R Z4906 u22 22),Z780,Z780⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6058,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7463 u80 80),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨(R Z1957 u110 110),(R (R Z6758 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2944 121),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z472,(R Z4358 u22 22),Z472,Z472⟩,⟨(R u91 Z1391 91),(R Z5433 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z7037,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z660,Z4578,Z660,Z660⟩,⟨Z1540,Z5616,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R (R Z7278 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3425⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4965 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1786,(R Z6174 u80 80),Z1786,Z1786⟩,⟨(R u37 Z2708 37),Z7536,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4991,Z883,Z883⟩,⟨Z1799,(R (R Z6212 u46 46) u110 110),Z1799,Z1799⟩,⟨(R u101 Z2729 101),(R Z7545 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z164 u8 8),Z4118,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,(R Z5209 u22 22),Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R Z6788 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z484,Z4380,Z484,Z484⟩,⟨(R u27 Z1396 27),(R Z5443 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2259 108),Z7058,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3234⟩,⟨⟨Z670,Z4590,Z670,Z670⟩,⟨Z1545,Z5660,Z1545,Z1545⟩,⟨(R u121 Z2529 121),(R Z7299 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z5065,Z930,Z930⟩,⟨(R u116 Z1847 116),Z6494,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2800 u120 120),Z7733,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4162,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5261,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2028 56),Z6861,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u121 Z2982 121)⟩,⟨⟨Z509,Z4444,Z509,Z509⟩,⟨(R u91 Z1429 91),(R Z5472 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2275 108),(R Z7144 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z718 u80 80),Z4646,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1572 27),Z5737,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2573,Z2573⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R Z5100 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1863 116),(R (R Z6608 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2855 u120 120),(R Z7767 u128 128),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z4230,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1344,(R Z5326 u22 22),Z1344,Z1344⟩,⟨Z2117,Z6927,Z2117,Z2117⟩,(R u108 Z3094 108)⟩,⟨⟨Z560,Z4508,Z560,Z560⟩,⟨Z1500,Z5511,Z1500,Z1500⟩,⟨Z2401,(R Z7191 u80 80),Z2401,Z2401⟩,Z3326⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨(R u24 Z1623 24),Z5850,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2616 u52 52),(R (R (R Z7447 u46 46) u80 80) u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1031 116),Z5145,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1899 101),(R Z6712 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R (R Z7806 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4312,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1379 91),Z5381,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2191 u44 44),Z7001,(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3158⟩,⟨⟨(R u108 Z611 108),Z4544,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1529,Z5569,Z1529,Z1529⟩,⟨Z2434,Z7254,Z2434,Z2434⟩,Z3380⟩,⟨⟨Z789,Z4926,Z789,Z789⟩,⟨Z1726,Z6071,Z1726,Z1726⟩,⟨(R u116 Z2688 116),(R (R (R Z7476 u46 46) u80 80) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z906 u22 22),Z5009,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1815,(R (R Z6270 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u101 Z2740 101),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z173 72),Z4128,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5213 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1974 37),(R (R Z6833 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z489,Z4404,Z489,Z489⟩,⟨(R u27 Z1401 27),(R Z5452 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2263 108),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z674,Z4602,Z674,Z674⟩,⟨Z1549,Z5708,Z1549,Z1549⟩,⟨Z2551,(R (R Z7314 u46 46) u110 110),Z2551,Z2551⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5074,Z934,Z934⟩,⟨Z1851,Z6538,Z1851,Z1851⟩,⟨(R Z2805 u120 120),(R Z7740 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4170,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5270,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u72 Z2055 72),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4458,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1455 21),(R Z5479 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2294 37),(R (R Z7160 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3277⟩,⟨⟨(R Z722 u110 110),Z4666,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1586 91),Z5751,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2579 116),(R Z7403 u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5114,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6620,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2861 56),(R Z7775 u128 128),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u72 Z386 72),Z4250,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1351,Z5353,Z1351,Z1351⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6938 u80 80),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u57 Z3112 57)⟩,⟨⟨Z570,Z4516,Z570,Z570⟩,⟨Z1506,Z5533,Z1506,Z1506⟩,⟨Z2411,(R (R (R Z7196 u46 46) u80 80) u110 110),Z2411,Z2411⟩,Z3341⟩,⟨⟨Z770,Z4724,Z770,Z770⟩,⟨(R (R Z1654 u88 88) u128 128),Z5954,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2626 116),(R (R Z7452 u80 80) u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5165,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1904 101),(R Z6733 u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2935 121),(R Z7811 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z455,(R Z4328 u22 22),Z455,Z455⟩,⟨(R u91 Z1383 91),Z5415,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),(R (R Z7010 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z639 u5 5),Z4552,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1533,Z5587,Z1533,Z1533⟩,⟨Z2445,Z7262,Z2445,Z2445⟩,Z3386⟩,⟨⟨(R Z798 u8 8),Z4941,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1759,Z6082,Z1759,Z1759⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7486 u80 80),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,Z5020,Z916,Z916⟩,⟨Z1822,(R Z6320 u80 80),Z1822,Z1822⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7691 u46 46) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z185 72),Z4140,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,(R Z5219 u22 22),Z1194,Z1194⟩,⟨(R u101 Z1988 101),(R Z6847 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z498,Z4420,Z498,Z498⟩,⟨(R u91 Z1421 91),(R Z5456 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z7090,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3265⟩,⟨⟨Z682,Z4616,Z682,Z682⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R Z2562 u52 52),Z7359,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z5087,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1855 108),Z6564,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2815 56),(R (R Z7754 u46 46) u110 110),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4184,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5315 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2074 57),(R Z6900 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,(R Z5487 u22 22),Z1476,Z1476⟩,⟨(R u101 Z2317 101),(R Z7173 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3281 56)⟩,⟨⟨Z728,Z4674,Z728,Z728⟩,⟨(R u91 Z1596 91),Z5771,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2583 116),(R Z7409 u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),Z5127,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1891 101),(R (R Z6656 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u24 Z2869 24) 56),(R (R (R Z7786 u46 46) u110 110) u128 128),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4268,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R u108 Z2157 108),(R (R Z6945 u80 80) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z589 u44 44),Z4524,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1513,Z5540,Z1513,Z1513⟩,⟨Z2420,(R (R Z7209 u46 46) u110 110),Z2420,Z2420⟩,Z3355⟩,⟨⟨(R Z774 u80 80),Z4732,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6006 u46 46) u110 110),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2646,(R Z7459 u80 80),Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5176,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6743,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2941 121),(R (R Z7835 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z463,(R Z4344 u22 22),Z463,Z463⟩,⟨(R u91 Z1388 91),(R Z5421 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R (R Z7025 u46 46) u110 110),Z2222,Z2222⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z644 u5 5),Z4564,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1537,Z5601,Z1537,Z1537⟩,⟨(R u108 Z2466 108),Z7267,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3413⟩,⟨⟨(R Z803 u8 8),(R Z4956 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1763,Z6130,Z1763,Z1763⟩,⟨(R (R u116 Z2699 116) u120 120),Z7522,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5058 u22 22),Z924,Z924⟩,⟨(R (R Z1843 u44 44) u52 52),Z6362,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2796,(R (R Z7718 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4150,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5236,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z6854,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z504,Z4430,Z504,Z504⟩,⟨(R u91 Z1425 91),(R Z5463 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),Z7132,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u56 Z3269 56)⟩,⟨⟨Z702,Z4626,Z702,Z702⟩,⟨(R u27 Z1560 27),Z5722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2567 u52 52),(R Z7376 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R Z5092 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1859 108),Z6591,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,Z7760,Z2850,Z2850⟩⟩,⟨⟨(R Z326 u5 5),Z4210,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1328,(R Z5320 u22 22),Z1328,Z1328⟩,⟨(R u121 Z2102 121),Z6912,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u91 Z554 91),Z4490,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),(R Z5506 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,(R (R Z7182 u46 46) u110 110),Z2382,Z2382⟩,Z3317⟩,⟨⟨Z739,Z4688,Z739,Z739⟩,⟨(R u24 Z1614 24),Z5782,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2587,(R (R (R Z7438 u46 46) u80 80) u110 110),Z2587,Z2587⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u116 Z1019 116),Z5140,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1895 101),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2916 57),(R Z7795 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z406,Z4288,Z406,Z406⟩,⟨(R u27 Z1365 27),Z5372,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2168 u110 110),(R (R Z6995 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),Z4532,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1524 u22 22),Z5546,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2430,Z7238,Z2430,Z2430⟩,Z3373⟩,⟨⟨Z781,Z4907,Z781,Z781⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6062,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2681 116),(R Z7465 u80 80),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R (R Z1142 u85 85) u88 88),Z5192,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),(R (R Z6773 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z7842 u46 46) u110 110) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z475,(R Z4360 u22 22),Z475,Z475⟩,⟨(R u91 Z1392 91),(R Z5434 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2254 108),(R Z7038 u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z665,Z4580,Z665,Z665⟩,⟨Z1541,Z5636,Z1541,Z1541⟩,⟨(R u57 Z2497 57),(R (R Z7280 u46 46) u110 110),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3432⟩,⟨⟨(R u65 Z859 65),Z4968,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,Z6194,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7537,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z5002,Z898,Z898⟩,⟨Z1812,Z6214,Z1812,Z1812⟩,⟨(R u101 Z2732 101),(R (R Z7552 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z166 u8 8),Z4120,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5210 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z1971 37),(R (R Z6792 u80 80) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z485,Z4384,Z485,Z485⟩,⟨(R u27 Z1397 27),(R Z5444 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2260 108),(R (R Z7062 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3251⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨Z1546,Z5662,Z1546,Z1546⟩,⟨Z2537,(R (R (R Z7301 u46 46) u80 80) u110 110),Z2537,Z2537⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5066,Z931,Z931⟩,⟨Z1848,Z6498,Z1848,Z1848⟩,⟨(R Z2801 u120 120),(R (R Z7735 u46 46) u110 110),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4164,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5265,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6869 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2998⟩,⟨⟨Z510,Z4446,Z510,Z510⟩,⟨(R u91 Z1430 91),(R Z5473 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,(R (R Z7146 u46 46) u110 110),Z2276,Z2276⟩,Z3274⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4648,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1580 91),Z5740,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z7390,Z2574,Z2574⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R Z5101 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6610,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2856 u120 120),(R (R Z7770 u46 46) u110 110),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z352,Z4242,Z352,Z352⟩,⟨Z1345,Z5329,Z1345,Z1345⟩,⟨Z2126,(R Z6935 u80 80),Z2126,Z2126⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨Z1501,Z5521,Z1501,Z1501⟩,⟨Z2404,(R Z7192 u80 80),Z2404,Z2404⟩,Z3331⟩,⟨⟨Z765,Z4706,Z765,Z765⟩,⟨(R u24 Z1626 24),Z5851,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R Z2619 u52 52),(R Z7448 u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1035 116),Z5146,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1901 101),Z6723,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7807 u46 46) u110 110) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4316 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1380 91),Z5400,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),(R (R Z7003 u46 46) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3173⟩,⟨⟨(R Z612 u80 80),Z4546,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1530,Z5570,Z1530,Z1530⟩,⟨Z2435,Z7255,Z2435,Z2435⟩,Z3382⟩,⟨⟨Z790,Z4927,Z790,Z790⟩,⟨(R Z1734 u38 38),Z6072,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2689 116),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z908 u22 22),Z5010,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1817,Z6282,Z1817,Z1817⟩,⟨Z2753,Z7558,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z178 72),(R Z4130 u22 22),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1158 24),(R Z5214 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1985 101),Z6839,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z491,Z4412,Z491,Z491⟩,⟨(R u27 Z1402 27),(R Z5453 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),(R (R Z7081 u80 80) u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z676,Z4604,Z676,Z676⟩,⟨Z1550,Z5709,Z1550,Z1550⟩,⟨Z2558,(R (R Z7347 u46 46) u110 110),Z2558,Z2558⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5077,Z935,Z935⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6545 u46 46) u110 110),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2806,(R (R Z7742 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z289 72),Z4178,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2058 u120 120),Z6881,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4460,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1461 21),(R Z5480 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2296 37),(R (R Z7161 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u56 Z3278 56)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4668,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2580 116),(R (R (R Z7405 u46 46) u80 80) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z990 24),Z5115,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6626 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2862 56),(R (R Z7782 u46 46) u110 110),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4256 u22 22),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1352,Z5363,Z1352,Z1352⟩,⟨(R u108 Z2145 108),(R (R (R Z6940 u46 46) u80 80) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z576,Z4518,Z576,Z576⟩,⟨Z1507,Z5534,Z1507,Z1507⟩,⟨Z2414,(R Z7197 u80 80),Z2414,Z2414⟩,Z3351⟩,⟨⟨(R Z771 u80 80),Z4726,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5990,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2627 116),(R (R (R Z7455 u46 46) u80 80) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5167,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1932 101),Z6734,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2938 121),Z7815,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z459,(R Z4332 u22 22),Z459,Z459⟩,⟨(R u91 Z1384 91),Z5416,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z7013,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3193⟩,⟨⟨(R Z640 u5 5),Z4554,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1534,Z5591,Z1534,Z1534⟩,⟨Z2455,Z7263,Z2455,Z2455⟩,Z3388⟩,⟨⟨(R Z799 u8 8),(R Z4953 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1760,Z6090,Z1760,Z1760⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7487 u80 80) u128 128),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,Z5039,Z918,Z918⟩,⟨Z1825,(R (R (R Z6326 u46 46) u80 80) u110 110),Z1825,Z1825⟩,⟨Z2784,Z7695,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z186 72),Z4144,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5220 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z6848,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z499,Z4424,Z499,Z499⟩,⟨(R u91 Z1422 91),(R Z5457 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),Z7118,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u56 Z3266 56)⟩,⟨⟨Z683,Z4618,Z683,Z683⟩,⟨(R u27 Z1554 27),Z5714,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),(R (R Z7364 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),(R Z5088 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1856 116),Z6570,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2824,(R (R Z7756 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4186,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5316 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),Z6907,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,(R Z5491 u22 22),Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z7174,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3282 56)⟩,⟨⟨Z729,Z4682,Z729,Z729⟩,⟨(R u91 Z1597 91),Z5772,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R (R Z7410 u80 80) u128 128),Z2584,Z2584⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1006 24),Z5136,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1892 101),(R (R Z6662 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7788,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4272,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1356,Z5367,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z6951,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z590 u44 44),Z4526,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,Z5541,Z1516,Z1516⟩,⟨Z2424,Z7210,Z2424,Z2424⟩,Z3357⟩,⟨⟨(R Z775 u80 80),Z4904,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6008 u46 46) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2675 116),(R (R Z7460 u80 80) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z5177,Z1139,Z1139⟩,⟨(R u101 Z1938 101),(R Z6747 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2942 121),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z469,(R Z4346 u22 22),Z469,Z469⟩,⟨(R u91 Z1389 91),(R Z5431 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨Z1538,Z5605,Z1538,Z1538⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z7270,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3415⟩,⟨⟨Z830,(R Z4957 u22 22),Z830,Z830⟩,⟨Z1765,(R (R Z6146 u46 46) u110 110),Z1765,Z1765⟩,⟨Z2700,(R (R Z7525 u46 46) u110 110),Z2700,Z2700⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5060,Z926,Z926⟩,⟨(R (R Z1844 u44 44) u52 52),Z6364,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2797,(R (R Z7720 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4154,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1199 u88 88),Z5247,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1999 101),(R Z6855 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z506,Z4432,Z506,Z506⟩,⟨(R u91 Z1426 91),(R Z5466 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),Z7135,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3270⟩,⟨⟨Z703,Z4638,Z703,Z703⟩,⟨(R u27 Z1565 27),Z5724,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2568 116),(R (R Z7383 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R Z5095 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1860 116),(R (R Z6605 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2852,Z7761,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z331 72),Z4212,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,(R Z5321 u22 22),Z1329,Z1329⟩,⟨(R u121 Z2106 121),Z6922,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z555 91),Z4496,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,(R Z5507 u22 22),Z1496,Z1496⟩,⟨Z2388,Z7183,Z2388,Z2388⟩,Z3319⟩,⟨⟨Z745,Z4690,Z745,Z745⟩,⟨(R u24 Z1620 24),Z5786,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2592,(R Z7441 u80 80),Z2592,Z2592⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z5141,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1896 101),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2924 57),(R Z7796 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4290,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1372 27),Z5375,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z6996,Z2170,Z2170⟩,(R u121 Z3149 121)⟩,⟨⟨Z605,Z4534,Z605,Z605⟩,⟨(R Z1526 u22 22),Z5548,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2431,(R (R Z7242 u46 46) u110 110),Z2431,Z2431⟩,Z3375⟩,⟨⟨Z783,Z4908,Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6066,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2682 116),(R Z7466 u80 80),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z4110,Z161,Z161⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5193 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z6774,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2946,(R Z7847 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z478,(R Z4364 u22 22),Z478,Z478⟩,⟨(R u91 Z1393 91),(R Z5440 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2255 108),(R (R Z7047 u46 46) u110 110),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3211⟩,⟨⟨Z666,Z4584,Z666,Z666⟩,⟨Z1542,Z5653,Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R (R Z7281 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩,⟨⟨(R u65 Z866 65),Z4969,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,Z6198,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7538 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u22 22),Z5003,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1813,Z6250,Z1813,Z1813⟩,⟨(R u101 Z2734 101),(R (R Z7554 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z167 u8 8),Z4122,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5211 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z1972 37),(R (R Z6800 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z486,Z4398,Z486,Z486⟩,⟨(R u27 Z1398 27),(R Z5445 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2261 108),(R Z7067 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3252⟩,⟨⟨Z672,Z4596,Z672,Z672⟩,⟨Z1547,Z5671,Z1547,Z1547⟩,⟨Z2541,(R (R Z7306 u80 80) u128 128),Z2541,Z2541⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z5072,Z932,Z932⟩,⟨(R u108 Z1849 108),(R (R Z6510 u46 46) u110 110),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2802 u120 120),Z7736,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4166,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5266,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u72 Z2050 72),(R (R Z6871 u46 46) u110 110),(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z511,Z4448,Z511,Z511⟩,⟨Z1446,(R Z5475 u22 22),Z1446,Z1446⟩,⟨(R u37 Z2290 37),Z7150,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4652,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1584 91),Z5742,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z7395,Z2577,Z2577⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z5104,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z6612,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2857 u120 120),Z7773,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4244,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2137,(R Z6936 u80 80),Z2137,Z2137⟩,Z3105⟩,⟨⟨Z566,Z4512,Z566,Z566⟩,⟨Z1503,Z5522,Z1503,Z1503⟩,⟨Z2406,(R Z7193 u80 80),Z2406,Z2406⟩,Z3337⟩,⟨⟨Z766,Z4708,Z766,Z766⟩,⟨Z1629,Z5852,Z1629,Z1629⟩,⟨(R u116 Z2621 116),(R Z7450 u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4064 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),Z5147,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1902 101),(R (R Z6725 u46 46) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),Z7809,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4320 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z5401,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z7007,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3180⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1531,Z5584,Z1531,Z1531⟩,⟨Z2443,(R (R Z7259 u46 46) u110 110),Z2443,Z2443⟩,Z3384⟩,⟨⟨Z793,Z4930,Z793,Z793⟩,⟨(R Z1735 u38 38),(R (R Z6078 u46 46) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2693 116),(R (R (R (R Z7478 u46 46) u80 80) u110 110) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z909 u22 22),Z5011,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1818,(R Z6306 u80 80),Z1818,Z1818⟩,⟨(R u56 Z2755 56),Z7564,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4132 u22 22),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u21 Z1164 21),(R Z5215 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1986 101),(R (R Z6842 u46 46) u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z496,Z4416,Z496,Z496⟩,⟨(R u27 Z1403 27),(R Z5454 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),Z7084,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z677,Z4610,Z677,Z677⟩,⟨Z1551,Z5710,Z1551,Z1551⟩,⟨Z2560,(R (R Z7356 u46 46) u110 110),Z2560,Z2560⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z5078,Z936,Z936⟩,⟨(R u108 Z1853 108),(R (R Z6546 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2811 56),Z7745,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z298,Z4180,Z298,Z298⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5313 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2064,(R Z6882 u128 128),Z2064,Z2064⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z534,Z4464,Z534,Z534⟩,⟨(R u21 Z1467 21),(R Z5481 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2313 101),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3279 56)⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨(R u91 Z1591 91),Z5760,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2581 116),(R Z7406 u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z995 24),Z5116,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1889 101),(R Z6628 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z7784 u46 46) u110 110),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4260,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1353,Z5364,Z1353,Z1353⟩,⟨(R u108 Z2147 108),(R Z6941 u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z582,Z4520,Z582,Z582⟩,⟨Z1510,Z5536,Z1510,Z1510⟩,⟨Z2416,(R Z7199 u80 80),Z2416,Z2416⟩,Z3352⟩,⟨⟨(R Z772 u80 80),Z4728,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5992,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2632,(R Z7456 u80 80),Z2632,Z2632⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5171,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1934 101),Z6737,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2939 121),(R Z7817 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z460,(R Z4336 u22 22),Z460,Z460⟩,⟨(R u91 Z1385 91),Z5417,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),(R (R Z7022 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3202⟩,⟨⟨(R Z642 u5 5),Z4556,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1535,Z5598,Z1535,Z1535⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7264 u128 128),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3390⟩,⟨⟨(R Z801 u8 8),(R Z4954 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1761,(R Z6098 u128 128),Z1761,Z1761⟩,⟨(R u116 Z2697 116),(R (R Z7488 u80 80) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5040,Z920,Z920⟩,⟨Z1831,(R (R (R Z6328 u46 46) u80 80) u110 110),Z1831,Z1831⟩,⟨Z2786,(R (R Z7699 u46 46) u110 110),Z2786,Z2786⟩⟩,⟨⟨Z191,Z4146,Z191,Z191⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5221 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R (R Z6850 u46 46) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨(R u91 Z1423 91),(R Z5461 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),(R (R Z7122 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3267⟩,⟨⟨Z685,Z4620,Z685,Z685⟩,⟨(R u27 Z1558 27),Z5715,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2564 u52 52),Z7368,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),(R Z5090 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1857,(R (R Z6578 u46 46) u110 110),Z1857,Z1857⟩,⟨Z2843,(R (R Z7757 u46 46) u110 110),Z2843,Z2843⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4188,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,(R Z5317 u22 22),Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z6908,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052⟩,⟨⟨(R u91 Z548 91),Z4476,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1489,(R Z5493 u22 22),Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z7178,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨Z731,Z4684,Z731,Z731⟩,⟨(R u91 Z1598 91),Z5773,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,(R Z7434 u80 80),Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),Z5138,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1893 101),(R (R Z6666 u46 46) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7789,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4276,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1357,Z5370,Z1357,Z1357⟩,⟨(R u108 Z2159 108),(R (R Z6953 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨Z1519,Z5544,Z1519,Z1519⟩,⟨Z2427,Z7212,Z2427,Z2427⟩,Z3359⟩,⟨⟨Z778,Z4905,Z778,Z778⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6042 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2676 116),(R (R (R Z7462 u46 46) u80 80) u110 110),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z6756,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2943 121),(R (R Z7840 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z471,(R Z4348 u22 22),Z471,Z471⟩,⟨(R u91 Z1390 91),(R Z5432 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2252 108),Z7034,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z656,Z4572,Z656,Z656⟩,⟨Z1539,Z5607,Z1539,Z1539⟩,⟨Z2488,(R Z7271 u128 128),Z2488,Z2488⟩,Z3417⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4964 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1773,(R (R Z6148 u46 46) u110 110),Z1773,Z1773⟩,⟨(R u37 Z2703 37),Z7528,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z5061,Z927,Z927⟩,⟨Z1845,Z6370,Z1845,Z1845⟩,⟨Z2798,(R (R Z7721 u46 46) u110 110),Z2798,Z2798⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R u24 Z1206 24),Z5258,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2000 101),(R (R Z6857 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z507,Z4434,Z507,Z507⟩,⟨(R u91 Z1427 91),(R Z5470 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2273 108),(R Z7136 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3271⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R u27 Z1566 27),Z5735,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2570 116),(R (R Z7385 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),(R Z5096 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6606 u46 46) u110 110),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2853 u120 120),(R Z7762 u128 128),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4222,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1330,(R Z5324 u22 22),Z1330,Z1330⟩,⟨(R u121 Z2109 121),Z6924,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u91 Z557 91),Z4502,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),(R Z5508 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,Z7186,Z2389,Z2389⟩,Z3321⟩,⟨⟨Z761,Z4692,Z761,Z761⟩,⟨(R u24 Z1621 24),Z5787,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2594,(R Z7444 u80 80),Z2594,Z2594⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,Z5142,Z1029,Z1029⟩,⟨(R u101 Z1897 101),Z6678,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),(R (R Z7803 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4304,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z5379,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2181,Z6999,Z2181,Z2181⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z606 108),Z4536,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1527,Z5549,Z1527,Z1527⟩,⟨Z2432,Z7246,Z2432,Z2432⟩,Z3376⟩,⟨⟨Z784,Z4910,Z784,Z784⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6069,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2683 116),(R (R Z7467 u80 80) u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4112,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5197,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1962 37),(R Z6782 u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),(R Z7848 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z480,(R Z4366 u22 22),Z480,Z480⟩,⟨Z1394,(R Z5441 u22 22),Z1394,Z1394⟩,⟨(R u108 Z2256 108),Z7054,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3219⟩,⟨⟨Z668,Z4586,Z668,Z668⟩,⟨Z1543,Z5655,Z1543,Z1543⟩,⟨(R u121 Z2519 121),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩,⟨⟨(R u65 Z872 65),Z4980,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1789,Z6202,Z1789,Z1789⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7540 u46 46) u110 110),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27220 ok27220)
