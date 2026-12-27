import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 756690508969213980) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806208975238511067168) (lf 806234502379896840) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1117024664285675688) (lf 90169483231246) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 138554572406908) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 10738393120) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 107762877497376) (lf 2007219) (lf 2007219))) (node (node (lf 5704491033) (lf 878294296917508126) (lf 5704491033) (lf 5704491033)) (node (lf 106114751783081) (lf 9150449837458353291292) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253129368) (lf 120952453726259) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329366109) (lf 15838576720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361549) (lf 1008913531397734458) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 1144016568389681196) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088807456) (lf 8707854069482969071624) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3522841))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 756691608480841758) (lf 55528894275619) (lf 55528894275619)) (node (lf 811075) (lf 806229005090111500) (lf 811075) (lf 811075)) (node (lf 59930565189677) (lf 130851414065166) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 112159850864772) (lf 107212988088350) (lf 112159850864772) (lf 112159850864772)) (node (lf 6789194545579406164104) (lf 9297942723055982067736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107603027) (lf 98417297195044) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 7231916400593078714404) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 900827139132686376) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 9298185919634883772444) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 76974940848136) (lf 16846119067) (lf 16846119067)) (lf 17114816751)) (node (node (lf 10551816850933027094542) (lf 954873085252239432) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564859) (lf 139654083887148) (lf 1564859) (lf 1564859)) (node (lf 13134604257418382426180) (lf 8707556834106585333772) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391779))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1026913085091496068) (lf 125353990062124) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 12013649934) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 90170288537626) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318991) (lf 136352529252472) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61026049777679) (lf 8264898035527627112476) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 135801497845808) (lf 16443482325) (lf 16443482325)) (node (lf 974935) (lf 1071946878650286116) (lf 974935) (lf 974935))) (node (node (lf 12416393353) (lf 116561319460908) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 1144001175226777630) (lf 516153) (lf 516153)) (node (lf 123709890928845) (lf 6051252706886319079432) (lf 123709890928845) (lf 123709890928845)) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 1144030866671910996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980025501) (lf 9371954894725486215220) (lf 16980025501) (lf 16980025501)) (node (lf 134706081079461) (lf 8117360102938608271372) (lf 134706081079461) (lf 134706081079461)) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 1135017066924834888) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 1112496870435356698) (lf 1695949) (lf 1695949)) (node (lf 9372026984762365821102) (lf 10335813658) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 792721505079361672) (lf 1135014318682636312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040583343) (lf 8412499009715336232988) (lf 16040583343) (lf 16040583343)) (node (lf 14430052505) (lf 14764703795) (lf 14430052505) (lf 14430052505)) (node (lf 8523833435) (lf 1071953475720052784) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983952621714) (lf 131954482987054) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 1080987067146305576) (lf 2023615) (lf 2023615)) (node (lf 17114603679) (lf 96766150443016) (lf 17114603679) (lf 17114603679)) (lf 3326221)) (node (node (lf 106113677910173) (lf 1144039662764933220) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 9298185957018279116896) (lf 8523341855) (lf 8523341855)) (node (lf 16175128745) (lf 990868892426141708) (lf 16175128745) (lf 16175128745)) (lf 3375425)))) (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 837755302262030364) (lf 1335331) (lf 1335331)) (node (lf 11806492703664302850080) (lf 882803942382665736) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 8255283307) (lf 8781388847497343172622) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653543) (lf 7379400274593406222360) (lf 11879653543) (lf 11879653543)) (node (lf 5436465167) (lf 87968916832288) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 882793496485330976) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046451145162756) (lf 1008913529518686238) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132504104607919) (lf 9371846795140289593372) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255152219) (lf 129754385449040) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180253) (lf 130856648556636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526441) (lf 1008922871206674476) (lf 12953526441) (lf 12953526441)) (node (lf 15101304993) (lf 1071931486695702536) (lf 15101304993) (lf 15101304993)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1116979578671136798) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1112496869495832588) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517228) (lf 1071934784022380558) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 25840603750407) (lf 107214061830190) (lf 25840603750407) (lf 25840603750407)) (node (lf 15704998050) (lf 8265042148516679974936) (lf 15704998050) (lf 15704998050)) (node (lf 14430134419) (lf 1112510065246175268) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 107763145932836) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 1144046257217454108) (lf 1482931) (lf 1482931)) (node (lf 51133398294557) (lf 78074452492296) (lf 51133398294557) (lf 51133398294557)) (lf 70927023841401)) (node (node (lf 10805829787) (lf 1035937878545055816) (lf 10805829787) (lf 10805829787)) (node (lf 16845856923) (lf 8412553062806469427246) (lf 16845856923) (lf 16845856923)) (node (lf 15369789637) (lf 720652911562194956) (lf 15369789637) (lf 15369789637)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 139647641436204) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 1112518859862933518) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503584176538449985582) (lf 96767358402586) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 97316511015053) (lf 878294296514854936) (lf 97316511015053) (lf 97316511015053)) (node (lf 91277957943850287122137102) (lf 9297915703657241051164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540295949585891350) (lf 13154803780) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2023639) (lf 1071946879858491428) (lf 2023639) (lf 2023639))) (node (node (lf 50029859676187) (lf 16106676268) (lf 50029859676187) (lf 50029859676187)) (node (lf 417815) (lf 954855485616783400) (lf 417815) (lf 417815)) (node (lf 139103053717709) (lf 720650712538939400) (lf 139103053717709) (lf 139103053717709)) (lf 3547567)) (node (node (lf 53328528793629) (lf 1135024766928781398) (lf 53328528793629) (lf 53328528793629)) (node (lf 138551351525532) (lf 1135039060378615872) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892455) (lf 8707745985290935238668) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1135023663994601556) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 98416626106394) (lf 1695939) (lf 1695939)) (node (lf 132507192107185) (lf 84670985928730) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 679955) (lf 85766403620892) (lf 679955) (lf 679955)) (node (lf 8781505959783715618958) (lf 9297942725255005323292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101239449) (lf 15838576691) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521691) (lf 878307492533633076) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 9298185926231953539112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465285902542) (lf 107761266884616) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3260687)) (node (node (lf 123705863954577) (lf 1144040762276560998) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 9298276029010826690656) (lf 17114341567) (lf 17114341567)) (node (lf 16175112361) (lf 6493947546356924235790) (lf 16175112361) (lf 16175112361)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 963856091828633628) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 9127780360) (lf 12953526449) (lf 12953526449)) (node (lf 1941739) (lf 8781442890692871716878) (lf 1941739) (lf 1941739))) (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 11879653541) (lf 9297861658262689251352) (lf 11879653541) (lf 11879653541)) (node (lf 16040714383) (lf 1071944680231256096) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 130852622024736) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 132503030800529) (lf 9298113862040845713436) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810651) (lf 135805658841168) (lf 1810651) (lf 1810651)) (node (lf 16980549869) (lf 15972958318) (lf 16980549869) (lf 16980549869))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 1117010363385823276) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8117206980551277395980) (lf 15504023779) (lf 15504023779)) (lf 3440927))) (node (node (node (lf 73733) (lf 3277149) (lf 73733) (lf 73733)) (node (lf 88255274414891845003001860) (lf 1008898685172187176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 16577036300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 990869991937769486) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593105864873598986) (lf 109964250185800) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926672416781) (lf 1144046256949018648) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933445) (lf 1112496871911751728) (lf 5704933445) (lf 5704933445)) (node (lf 16980549813) (lf 882795695508586532) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 1116999921246863400) (lf 3825410057) (lf 3825410057)) (node (lf 1482805) (lf 756691601769955358) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 639585922467348488) (lf 68725718556701) (lf 68725718556701)) (lf 70927023808577)) (node (node (lf 10805829775) (lf 1144024269602144328) (lf 10805829775) (lf 10805829775)) (node (lf 12953542813) (lf 1080987067548958766) (lf 12953542813) (lf 12953542813)) (node (lf 125909316706469) (lf 720652914783420428) (lf 125909316706469) (lf 125909316706469)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 1026922979286351930) (lf 3154436131) (lf 3154436131)) (node (lf 1646729) (lf 135799216537614) (lf 1646729) (lf 1646729)) (node (lf 132507192058063) (lf 882790194729222170) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417976457) (lf 878300893584719896) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040468655) (lf 864776894657429532) (lf 16040468655) (lf 16040468655)) (node (lf 1761431) (lf 135802840023108) (lf 1761431) (lf 1761431)) (node (lf 1693419988264583224) (lf 8707746005082144538672) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85232590957988797898440714) (lf 139651063988268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 7379508369780556333096) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 720650715760164872) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211529)) (node (node (lf 53330676293657) (lf 131956429316192) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1144046260170244168) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 130851279847436) (lf 16040911075) (lf 16040911075)) (lf 3522871))) (node (node (node (lf 9740205152083657170950) (lf 3424627) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31339370061861) (lf 1026943870007279712) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925315) (lf 1062947928685772826) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 90170691190816) (lf 1007733) (lf 1007733))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7822257242551085383708) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950537) (lf 15972810803) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 990899676335702084) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214830093) (lf 1026927929504596020) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465017401502) (lf 120955406614536) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3195157)) (node (node (lf 106113677893777) (lf 1135043458626453624) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 1135043461646352504) (lf 12819226783) (lf 12819226783)) (node (lf 16712081577) (lf 8117261024846317568014) (lf 16712081577) (lf 16712081577)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 131951865495580) (lf 24741763391523) (lf 24741763391523)) (node (lf 869299194036617376) (lf 74774777298952) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925347) (lf 882783600880680974) (lf 1925347) (lf 1925347))) (node (node (lf 1206988891270258698) (lf 3441023) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101716705222793) (lf 1116976278525018136) (lf 101716705222793) (lf 101716705222793)) (node (lf 184723389923400) (lf 11006271524) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121131061) (lf 1071944679627030560) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893331) (lf 878297596123529256) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026295952) (lf 9298167905236374257692) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794259) (lf 16576938064) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 1071986461069115472) (lf 2089087) (lf 2089087))) (node (node (lf 18144022421519) (lf 131954483134528) (lf 18144022421519) (lf 18144022421519)) (node (lf 1414164371814629402) (lf 1144037459110920236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 59930162520101) (lf 7231817308207136849932) (lf 59930162520101) (lf 59930162520101)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 109960827043884) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 806229005224329230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994218402152652) (lf 87971265249306) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113811198713999) (lf 123158389719136) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060967) (lf 6420223628153316507676) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832804051) (lf 16577331248) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 130852890460196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893321) (lf 107214463729708) (lf 10268893321) (lf 10268893321)) (node (lf 134702591025317) (lf 1026907583170314270) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492372788973043740) (lf 84671522357256) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 1035944475614822484) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980074653) (lf 9298185929530488422446) (lf 16980074653) (lf 16980074653)) (node (lf 16443547845) (lf 8117306059743079727116) (lf 16443547845) (lf 16443547845)) (lf 3211569))) (node (node (node (lf 9666265043505212620807) (lf 3195245) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 11745435815) (lf 131954281414720) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 1112479278249050138) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 10335420442) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 720655664502898824) (lf 1008913529116033048) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403519221903) (lf 1116978477548273692) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150809) (lf 655411) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 130853695766576) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 954870335063883822) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 1080969474959999016) (lf 1466535) (lf 1466535)) (node (lf 17114603739) (lf 8117306057544056471560) (lf 17114603739) (lf 17114603739)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 9298185950421209350228) (lf 4228341807) (lf 4228341807)) (node (lf 16711999717) (lf 1071933684510752780) (lf 16711999717) (lf 16711999717)) (lf 3473723))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724719606218145828) (lf 1135030261064368224) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906480325) (lf 882803943993278496) (lf 15906480325) (lf 15906480325)) (node (lf 2023669) (lf 96767761055776) (lf 2023669) (lf 2023669))) (node (node (lf 5704458259) (lf 131954482839580) (lf 5704458259) (lf 5704458259)) (node (lf 1369121227842879528) (lf 9371783744745506291740) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 1048627) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889607277) (lf 8707854102468317904964) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478164982626875817996) (lf 1144021519816441908) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8120705081) (lf 954865381221548076) (lf 8120705081) (lf 8120705081)) (node (lf 53332555735073) (lf 990866690986868744) (lf 53332555735073) (lf 53332555735073)) (lf 3326229)) (node (node (lf 123705863905425) (lf 83572547747864) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862583857) (lf 806222407751811080) (lf 70922862583857) (lf 70922862583857)) (node (lf 1117024664420122792) (lf 87970459942926) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 85771571003420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11806492703664705568800) (lf 1112479277041090568) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 738668409583337486) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 139654084034686) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097415308) (lf 16577200160) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 882793493264105504) (lf 2023651) (lf 2023651))) (node (node (lf 5704687641) (lf 107212987269150) (lf 5704687641) (lf 5704687641)) (node (lf 97318524493969) (lf 8265042150715703230492) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867118911640) (lf 120958292295760) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14020102025499227619436) (lf 15972810832) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506572230797) (lf 1026927929907249210) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622761) (lf 131954280759340) (lf 12416622761) (lf 12416622761)) (node (lf 1843421) (lf 8781641045777941495816) (lf 1843421) (lf 1843421)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 86871082631198) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1112473779751305228) (lf 1614019) (lf 1614019)) (node (lf 68726792429613) (lf 9530507278) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112160656195725) (lf 107213659177000) (lf 112160656195725) (lf 112160656195725)) (node (lf 12483674274) (lf 8264952076524132401176) (lf 12483674274) (lf 12483674274)) (node (lf 102157552558725185994768402) (lf 90167940087844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564533) (lf 96768029491236) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 9371972895929856196636) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 630578719991365640) (lf 1810525) (lf 1810525)) (lf 17114816703)) (node (node (lf 88521357615255) (lf 963880284506996808) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 1135043453861691436) (lf 12819325083) (lf 12819325083)) (node (lf 13134604257418382426148) (lf 6493974566855176880140) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457315))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 16107307052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 180325276262468) (lf 16577052686) (lf 180325276262468) (lf 180325276262468)) (node (lf 69826438291503) (lf 738675006653104154) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354310790) (lf 138551552508028) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61027123585039) (lf 8412471988117571960860) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416773) (lf 990888681219186736) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 90168544067620) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278472) (lf 123151745310764) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466983) (lf 1135039058096914462) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 6493974564656153624584) (lf 139103322218709) (lf 139103322218709)) (lf 3252619)) (node (node (lf 1318945) (lf 1026938375871692886) (lf 1318945) (lf 1318945)) (node (lf 105565599989916) (lf 9150611983537613340730) (lf 105565599989916) (lf 105565599989916)) (node (lf 130307497435301) (lf 107761535320076) (lf 130307497435301) (lf 130307497435301)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 15503581351) (lf 1008922874427998292) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 12013748250) (lf 1679555) (lf 1679555)) (node (lf 9372026984762097385646) (lf 990876586591518746) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 8486285986010308657180) (lf 16040452239) (lf 16040452239)) (node (lf 16711868569) (lf 14765416540) (lf 16711868569) (lf 16711868569)) (node (lf 8523833403) (lf 8707854091473201627184) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 9150593959243499175976) (lf 1368215) (lf 1368215)) (node (lf 17114554583) (lf 792708306576998408) (lf 17114554583) (lf 17114554583)) (lf 3162383)) (node (node (lf 88521357598865) (lf 131956831969382) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575611) (lf 1117024664016584800) (lf 12953575611) (lf 12953575611)) (node (lf 16711999657) (lf 1062926486464200716) (lf 16711999657) (lf 16711999657)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 10699552943005363372067) (lf 864776900026302492) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575601) (lf 1112496869227397128) (lf 12953575601) (lf 12953575601)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 3375485) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 7822122132363240767512) (lf 11342766217) (lf 11342766217)) (node (lf 7449731087) (lf 135800424103968) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 10738073632) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645553180690) (lf 1026927928028200990) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132503030849681) (lf 8265096193911231774748) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241869851) (lf 135805524607056) (lf 6241869851) (lf 6241869851)) (node (lf 16980599021) (lf 14764998748) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832378013) (lf 1144021520219095098) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 1117009263874179116) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 5903597691702104670220) (lf 6913040483) (lf 6913040483)) (lf 3326235))) (node (node (node (lf 873787397950718084) (lf 3178845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 1134993977180651550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 9395658764) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429788191944845590572) (lf 78073916162062) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879698046982) (lf 107214464483380) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128655344124066) (lf 9298167903037351002136) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698569875) (lf 1071946879254511652) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 882795692287361060) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910025) (lf 1035935127954047016) (lf 1677910025) (lf 1677910025)) (node (lf 1532083) (lf 9298275991627431346204) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 639585919246123016) (lf 68725987057749) (lf 68725987057749)) (lf 70927023841377)) (node (node (lf 88521357582479) (lf 131954818703432) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325083) (lf 9298059828740921819182) (lf 12819325083) (lf 12819325083)) (node (lf 15369789605) (lf 8117288045344570212364) (lf 15369789605) (lf 15369789605)) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 2751782947) (lf 1008901983707070510) (lf 2751782947) (lf 2751782947)) (node (lf 1646789) (lf 1071955127135223822) (lf 1646789) (lf 1646789)) (node (lf 13503584176538181550126) (lf 792718202181648410) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520417992841) (lf 83567380365336) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879702695) (lf 9371702679952213475356) (lf 11879702695) (lf 11879702695)) (node (lf 1540295949585891350) (lf 13154312260) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2039929) (lf 107763951239216) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 16107724844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730989123072213014) (lf 131952669982760) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 8117288043145546956808) (lf 139103053717661) (lf 139103053717661)) (lf 3358983)) (node (node (lf 35736342749209) (lf 1026943873429831776) (lf 35736342749209) (lf 35736342749209)) (node (lf 138550948823196) (lf 1144046259633373248) (lf 138550948823196) (lf 138550948823196)) (node (lf 13208400242012121219110) (lf 9395896332) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424567))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 1008923973939626070) (lf 26940786663461) (lf 26940786663461)) (node (lf 1794255) (lf 84670381948954) (lf 1794255) (lf 1794255)) (node (lf 16175194289) (lf 8707854079378573721626) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812127763) (lf 107212853051420) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 9371729701549977747484) (lf 1450033) (lf 1450033)) (node (lf 16711852233) (lf 15839158380) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378253) (lf 900827139937992756) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 1117024660258488360) (lf 1515577) (lf 1515577)) (node (lf 1008926177661403294) (lf 882780299124572168) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3293455)) (node (node (lf 123708011454623) (lf 136355549569144) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 9298276031209849946212) (lf 12819325103) (lf 12819325103)) (node (lf 16711983305) (lf 7231817309306648477710) (lf 16711983305) (lf 16711983305)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3293521) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 1008892088102420508) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 16577003528) (lf 12953526433) (lf 12953526433)) (node (lf 16040943843) (lf 107761669537806) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 7379409281792660979736) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 1112519960582537248) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389599349) (lf 10738466848) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910023) (lf 1144021518340046878) (lf 1677910023) (lf 1677910023)) (node (lf 132504104607889) (lf 9371900838335818137628) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853203) (lf 8590590003) (lf 14832853203) (lf 14832853203)) (node (lf 16980549853) (lf 1062970465587003472) (lf 16980549853) (lf 16980549853))) (node (node (lf 18144022454295) (lf 1008913531800387648) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622809) (lf 131956428505132) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 8781289767206029213708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3293533) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1134999474738790440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 98415686582284) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091597) (lf 1062927585975828494) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387271) (lf 116561319952468) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820741) (lf 11811577904) (lf 6241820741) (lf 6241820741)) (node (lf 16443547861) (lf 11006509092) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639461) (lf 1080956280149180446) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441861204) (lf 5903651732698609958920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023611969)) (node (node (lf 12819112095) (lf 963886881576763476) (lf 12819112095) (lf 12819112095)) (node (lf 16980123835) (lf 9150593962542034059310) (lf 16980123835) (lf 16980123835)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413)) (lf 3522857))) (node (node (node (lf 1006706695) (lf 3506535) (lf 1006706695) (lf 1006706695)) (node (lf 3154436103) (lf 1116994971833925690) (lf 3154436103) (lf 3154436103)) (node (lf 647235) (lf 1112477079225761818) (lf 647235) (lf 647235)) (node (lf 132507192058031) (lf 8117450182627737239578) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316510998665) (lf 878307490654584856) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221927) (lf 954848888547016732) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255893) (lf 1071964475467087940) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756623416) (lf 11811815472) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85232590957989897410068490) (lf 878300895061114926) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515671) (lf 8412553059507934543912) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 6493992579054663139336) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3227913)) (node (node (lf 10625612834976808796184) (lf 1117015865977405536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9298276015816687157320) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 9396289548) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 9740205152083657170948) (lf 3506547) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786647049) (lf 1035951069262037088) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 738678303241830432) (lf 1925339) (lf 1925339)) (node (lf 1007699) (lf 738678305187987488) (lf 1007699) (lf 1007699))) (node (node (lf 945853788618670227) (lf 963877533110681628) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416605737) (lf 1080966175619760156) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101141145) (lf 15973376110) (lf 15101141145) (lf 15101141145)) (node (lf 16846119099) (lf 1062957271447371844) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241394717) (lf 131954483036212) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 1144034166482518174) (lf 129751499767816) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3227925)) (node (node (lf 123705863938193) (lf 1144050657881211000) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 1144050660901109880) (lf 17114325167) (lf 17114325167)) (node (lf 16174882985) (lf 8707556835206096961550) (lf 16174882985) (lf 16174882985)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 1116978479159509020) (lf 29139809902627) (lf 29139809902627)) (node (lf 1597507) (lf 135798813491208) (lf 1597507) (lf 1597507)) (node (lf 2056427) (lf 9530114062) (lf 2056427) (lf 2056427))) (node (node (lf 9887652997285959254020) (lf 107212585435160) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416589993) (lf 1134990677302935576) (lf 12416589993) (lf 12416589993)) (node (lf 184724396580942) (lf 12013830180) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566565) (lf 87969520812064) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880016) (lf 9371954881531346681884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 2056411) (lf 1112518865097424988) (lf 2056411) (lf 2056411)) (node (lf 70927023825007) (lf 130850474541136) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 17044242358287) (lf 1116999922857476160) (lf 17044242358287) (lf 17044242358287)) (node (lf 1414197357364863026) (lf 131956696973356) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 64328745918533) (lf 84671790792716) (lf 64328745918533) (lf 64328745918533)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 116557896908844) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1112473779885522958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399416012) (lf 720660608143589402) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 783713206245908614) (lf 125357412974692) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34637904994319) (lf 6862945485923151052828) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916741) (lf 96762392371248) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 11006902308) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 105557613084716) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443154597) (lf 131951998894110) (lf 16443154597) (lf 16443154597)) (node (lf 12839492374438441811996) (lf 693629114774667272) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926620958785)) (node (node (lf 10671579279) (lf 131955624009812) (lf 10671579279) (lf 10671579279)) (node (lf 12953493661) (lf 9298276001523035996206) (lf 12953493661) (lf 12953493661)) (node (lf 16443547813) (lf 7231916387398939181068) (lf 16443547813) (lf 16443547813)) (lf 3309873))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 1008916277358231624) (lf 15503532199) (lf 15503532199)) (node (lf 745539) (lf 792718200235491354) (lf 745539) (lf 745539)) (node (lf 9372026984762366017742) (lf 120956614574106) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792713258540826760) (lf 1026927927625547800) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11745419407) (lf 1134992876326191132) (lf 11745419407) (lf 11745419407)) (node (lf 15101255881) (lf 1466448) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 11812208688) (lf 8523849851) (lf 8523849851))) (node (node (lf 981871590655615122) (lf 1008913530592428078) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 8265096200508301541416) (lf 1466519) (lf 1466519)) (node (lf 15101288607) (lf 8781388844198808289288) (lf 15101288607) (lf 15101288607)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 131956697751652) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 1135039061720793172) (lf 4228341791) (lf 4228341791)) (node (lf 15504023721) (lf 76974404534284) (lf 15504023721) (lf 15504023721)) (lf 3506491))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920688686960707141640) (lf 1144037460319125600) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13758931085) (lf 1112496870838009888) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 792721500716531744) (lf 2056437) (lf 2056437))) (node (node (lf 5704491027) (lf 1116999920441557020) (lf 5704491027) (lf 5704491027)) (node (lf 1369129474381430828) (lf 7379562406379015110684) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 1466496) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 68727732019293) (lf 990899678751719492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521223397517) (lf 878307492936286266) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 131953878057004) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313249) (lf 1062924286098538504) (lf 70925010313249) (lf 70925010313249)) (lf 3375385)) (node (node (lf 123708011454617) (lf 1026904287588679704) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862534705) (lf 1112467182413004808) (lf 70922862534705) (lf 70922862534705)) (node (lf 1080990369708572840) (lf 720654011073822734) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 783712106733486108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11806492703664705503264) (lf 792708304630841352) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7449976939) (lf 8117306060842591354894) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766245) (lf 1135043455203901560) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 87966299349024) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8117450185926272122912) (lf 2023635) (lf 2023635))) (node (node (lf 5704687645) (lf 878307491057238046) (lf 5704687645) (lf 5704687645)) (node (lf 132503030849705) (lf 9150485866255372320796) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 120954265763920) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 1048656) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345243) (lf 131954483085370) (lf 14832345243) (lf 14832345243)) (node (lf 12416622745) (lf 131954817695788) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 8781713103371979554824) (lf 15101304993) (lf 15101304993)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1008893187614048286) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1112477078286237708) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 990869989521752078) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 112160656171140) (lf 9664225324) (lf 112160656171140) (lf 112160656171140)) (node (lf 15704899746) (lf 1080962876816392216) (lf 15704899746) (lf 15704899746)) (node (lf 14698586323) (lf 135800692539428) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 792723699739787300) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 963877533915988008) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 1117024659453181980) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 5682236760618164142088) (lf 68725987057755) (lf 68725987057755)) (lf 17114718399)) (node (node (lf 88521357615247) (lf 1008916280780783688) (lf 88521357615247) (lf 88521357615247)) (node (lf 1532059) (lf 1144050653250650156) (lf 1532059) (lf 1532059)) (node (lf 13134604253569890156580) (lf 7231844329804901122060) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 136349106503724) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 180324806459400) (lf 98415820800014) (lf 180324806459400) (lf 180324806459400)) (node (lf 13503584176538450182222) (lf 738675009874329626) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 79724190736521) (lf 139651064135806) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142112670088899641358) (lf 1080956280014962716) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206597) (lf 1112510066051481648) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089207) (lf 8707854084876131860516) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 123158389325868) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 837761893560320040) (lf 466967) (lf 466967)) (node (lf 123709890928797) (lf 7231844327605877866504) (lf 123709890928797) (lf 123709890928797)) (lf 3326211)) (node (node (lf 18144022470681) (lf 131955758227542) (lf 18144022470681) (lf 18144022470681)) (node (lf 138551351525556) (lf 1080987068756918336) (lf 138551351525556) (lf 138551351525556)) (node (lf 134705543946405) (lf 882782498147827724) (lf 134705543946405) (lf 134705543946405)) (lf 3522869))) (node (node (node (lf 747680011046158471) (lf 3285391) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15503515783) (lf 1026937272937513044) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 16577151002) (lf 1794253) (lf 1794253)) (node (lf 9372022478413690945710) (lf 1062934181703188506) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 188435) (lf 878288799225069596) (lf 188435) (lf 188435)) (node (lf 131403384938639) (lf 1080959578549895196) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239497) (lf 14764925020) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 990888683635441712) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830107) (lf 1135014320159031342) (lf 2214830107) (lf 2214830107)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 17114554527) (lf 8117360100739585015816) (lf 17114554527) (lf 17114554527)) (lf 3211535)) (node (node (lf 106113677910169) (lf 1117019164512288870) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1135039062526099552) (lf 12953575599) (lf 12953575599)) (node (lf 16712081637) (lf 5903651735997144842254) (lf 16712081637) (lf 16712081637)) (lf 3506497)))) (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 900805697045331996) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 9127223304) (lf 12953575585) (lf 12953575585)) (node (lf 15906726115) (lf 792711605111881742) (lf 15906726115) (lf 15906726115))) (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 8264843990133075312664) (lf 101716705222821) (lf 101716705222821)) (node (lf 1958095) (lf 1062937480237834272) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 120957017227296) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645553131524) (lf 131954482855966) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106114751733905) (lf 8412670146501176623132) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107586587) (lf 130853897093200) (lf 6107586587) (lf 6107586587)) (node (lf 16980599005) (lf 130857722298476) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345229) (lf 900827140743299136) (lf 14832345229) (lf 14832345229)) (node (lf 16711688377) (lf 1135023662652096556) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 78074720927756) (lf 6778806307) (lf 6778806307)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 92368640770088) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953868501719538221060) (lf 12013633548) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441399468076) (lf 8707854072781503954958) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593097067773902854) (lf 107214867136570) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 1117024659184746520) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1112519960850972708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 8117450188125295378468) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797321) (lf 131952670171176) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 9372062967922403770396) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 8117206978352254140424) (lf 53332555767837) (lf 53332555767837)) (lf 70927023841345)) (node (node (lf 10805829783) (lf 1117002671837872200) (lf 10805829783) (lf 10805829783)) (node (lf 16845856923) (lf 9298113871936450363438) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681093) (lf 8707583855704349605900) (lf 130307497681093) (lf 130307497681093)) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 3154452519) (lf 1135002773273673774) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 1112519959374577678) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 8117360110635189665818) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 107212584615960) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819243183) (lf 783712100156801052) (lf 12819243183) (lf 12819243183)) (node (lf 188024407908374) (lf 16577495108) (lf 188024407908374) (lf 188024407908374)) (node (lf 1693423836756623476) (lf 882802289357127728) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85232590831888008332066826) (lf 136352529055788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 1134999473395957800) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 8707583853505326350344) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3383707)) (node (node (lf 53328528793625) (lf 1035951072684589152) (lf 53328528793625) (lf 53328528793625)) (node (lf 138551351476380) (lf 1117024662405972040) (lf 138551351476380) (lf 138551351476380)) (node (lf 1612353544697692198) (lf 120955675049996) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473719))) (node (node (node (lf 9740205143286557491204) (lf 3359091) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 1117010364996714582) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925327) (lf 135800021450778) (lf 1925327) (lf 1925327)) (node (lf 16175177905) (lf 990876589007536154) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 7822230220953321111580) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295834777) (lf 15838666860) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361947) (lf 954870335466537012) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 1135039058768003112) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465285902494) (lf 882780302345797640) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3326223)) (node (node (lf 88521223381137) (lf 138554572824700) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 9372063007504822370404) (lf 12819325087) (lf 12819325087)) (node (lf 16711983273) (lf 84671925010446) (lf 16711983273) (lf 16711983273)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1859747) (lf 1026906486611935260) (lf 1859747) (lf 1859747)) (node (lf 12953460897) (lf 74772159815688) (lf 12953460897) (lf 12953460897)) (node (lf 16846282987) (lf 882783597659455502) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12416524453) (lf 1008889885857513496) (lf 12416524453) (lf 12416524453)) (node (lf 1513262256791076936) (lf 882803944261713956) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131109) (lf 990879885126402080) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 92363473387560) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912512144) (lf 1080987066340999196) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16846135515) (lf 12013535312) (lf 16846135515) (lf 16846135515)) (node (lf 16980484317) (lf 1071977664975962192) (lf 16980484317) (lf 16980484317))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 1117015860944044076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 639588121490604044) (lf 1876069) (lf 1876069)) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608580) (lf 102264245534764) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172896167502018) (lf 135799081926668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167116) (lf 1071934785230585870) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 117660831580246) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 1080950782456741916) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 12013928496) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 120957285662756) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 1144021519011135528) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716797751741530148) (lf 810734797835304990) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839366271999406669852) (lf 6051225685288554807304) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 12550840477) (lf 9298167915131978907694) (lf 12550840477) (lf 12550840477)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933)) (lf 3440943))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (node (lf 6912598055) (lf 1135009370343440442) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 738675004706947098) (lf 745551) (lf 745551)) (node (lf 140203907735759) (lf 8707745992987516633114) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97317584773261) (lf 900827138058944536) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015240155279) (lf 1008892084880769052) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150857) (lf 107764153057348) (lf 14430150857) (lf 14430150857)) (node (lf 2040053) (lf 120958090969136) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 878307492130979886) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023609) (lf 1080966176425066536) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 90169080578056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326217)) (node (node (lf 10625756950164884652056) (lf 1135030264486920288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 8412724220483030745172) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720846502) (lf 990868890010124300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391803))) (node (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 131956428898400) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398220994) (lf 738678307805233184) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 811091) (lf 8117306070738196004896) (lf 811091) (lf 811091))) (node (node (lf 1946361875) (lf 1008913529384468508) (lf 1946361875) (lf 1946361875)) (node (lf 11215908654132681343016) (lf 9150422815860589019164) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950489) (lf 15972884590) (lf 16711950489) (lf 16711950489)) (node (lf 9372081034554964132026) (lf 1071964470836330564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129505521677) (lf 1116999922052169780) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 9372080988917983051816) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 130851011411976) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 123708011454621) (lf 1144052856904466556) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 1144052859924365436) (lf 17114325151) (lf 17114325151)) (node (lf 16711753897) (lf 8781343811501069385742) (lf 16711753897) (lf 16711753897)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 1134992877669023772) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 990866690986631176) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 120955809267726) (lf 1941613) (lf 1941613))) (node (node (lf 85771571798148) (lf 85771571191836) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879653513) (lf 8264925054926368129048) (lf 11879653513) (lf 11879653513)) (node (lf 184724396580936) (lf 16577232932) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389566549) (lf 8707854082677108604960) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 878304193193394216) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497287824) (lf 1080989265364287516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794203) (lf 1071977665580089436) (lf 1794203) (lf 1794203)) (node (lf 70927023726655) (lf 1062970466929311836) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 34636696870927) (lf 1135014321366990912) (lf 34636696870927) (lf 34636696870927)) (node (lf 11585104751532957909018) (lf 136355548954668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 64328745918501) (lf 693631313797922828) (lf 64328745918501) (lf 64328745918501)) (lf 3326241))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 117657408553004) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412670172895966150788) (lf 806232303759261710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598604) (lf 8117288053041151606810) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 927828394321764486) (lf 126456924602470) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61027123601455) (lf 7084306414808068325404) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785989) (lf 98418102501424) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 990882084149657636) (lf 1040503) (lf 1040503))) (node (node (lf 10805780617) (lf 107215269134380) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 1116979577059901470) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 8117261021547782684680) (lf 123709890978005) (lf 123709890978005)) (lf 3162371)) (node (node (lf 10671546511) (lf 1117009268907638868) (lf 10671546511) (lf 10671546511)) (node (lf 16980123829) (lf 1080987067951611956) (lf 16980123829) (lf 16980123829)) (node (lf 15369543845) (lf 96766418878476) (lf 15369543845) (lf 15369543845)) (lf 3326257))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 11745419427) (lf 131954818285640) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 792718204798894106) (lf 876635) (lf 876635)) (node (lf 9372026984762366017710) (lf 129752707727386) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 792721505079378060) (lf 131954482806808) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16040452263) (lf 1144000075715149852) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 974928) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 990888681219424304) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983952629915) (lf 1026927929101942830) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 9298113868637915480104) (lf 1564839) (lf 1564839)) (node (lf 17114603735) (lf 738665114269679624) (lf 17114603735) (lf 17114603735)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 9298276022413756923988) (lf 8523341883) (lf 8523341883)) (node (lf 16712081639) (lf 8707854071681992327180) (lf 16712081639) (lf 16712081639)) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920724715757726105608) (lf 1117018061578109028) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906611405) (lf 10737836064) (lf 15906611405) (lf 15906611405)) (node (lf 2007267) (lf 8117360113933724549152) (lf 2007267) (lf 2007267))) (node (node (lf 5704687635) (lf 1135014318951071772) (lf 5704687635) (lf 5704687635)) (node (lf 1369129474381430824) (lf 7822284264148849655836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 1048695) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889558125) (lf 1062957272789778500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805813403) (lf 900827140340645946) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 1116994970222805036) (lf 8120639529) (lf 8120639529)) (node (lf 70925010214945) (lf 1071931485487497224) (lf 70925010214945) (lf 70925010214945)) (lf 3424537)) (node (node (lf 123708011454609) (lf 131951597060120) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862534689) (lf 806229004821676040) (lf 70922862534689) (lf 70922862534689)) (node (lf 1117019166727536808) (lf 8117288046444081840142) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490121))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (node (lf 8265006124671490523280) (lf 810733704497758236) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268019740704) (lf 882780298319126536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742819) (lf 8707601871202370748430) (lf 7315742819) (lf 7315742819))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 7084252369413516525592) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 98417028759584) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8707745996286051516448) (lf 2056419) (lf 2056419))) (node (node (lf 10182836931263069306884) (lf 954870333990141982) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 106114751783057) (lf 9298059818845317169180) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869907) (lf 135804450734160) (lf 6241869907) (lf 6241869907)) (node (lf 14020088513050675347548) (lf 129757136912476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805813389) (lf 1116999922454822970) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 963886874261880876) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 1062924287440945160) (lf 1843361) (lf 1843361)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1026907586123563038) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 806234502648332300) (lf 1859779) (lf 1859779)) (node (lf 1639370194860933164) (lf 1062927584633421838) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1171471) (lf 13087408172) (lf 1171471) (lf 1171471)) (node (lf 15704998062) (lf 9150395792063801491480) (lf 15704998062) (lf 15704998062)) (node (lf 14295916691) (lf 990882084149420068) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 8117360116132747804708) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 1135039057962696732) (lf 417811) (lf 417811)) (node (lf 68725718605909) (lf 6051171642093026263048) (lf 68725718605909) (lf 68725718605909)) (lf 1148555360443678910)) (node (node (lf 105014166282395) (lf 1026930679290298440) (lf 105014166282395) (lf 105014166282395)) (node (lf 2056379) (lf 1144052852273938476) (lf 2056379) (lf 2056379)) (node (lf 15906676963) (lf 87970325725196) (lf 15906676963) (lf 15906676963)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 138548129792044) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 180325276262408) (lf 135799216144398) (lf 180325276262408) (lf 180325276262408)) (node (lf 13503516619794991923246) (lf 7231916395095520575514) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520417992845) (lf 878287699444989976) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142328850567662002214) (lf 9150341751067296202780) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364932) (lf 13153894451) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023655) (lf 990882086565675044) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 125357412614188) (lf 32437673631771) (lf 32437673631771)) (node (lf 417831) (lf 864783491727196200) (lf 417831) (lf 417831)) (node (lf 139103322218653) (lf 87970057289736) (lf 139103322218653) (lf 139103322218653)) (lf 3514795)) (node (node (lf 35736342749213) (lf 1117010368419266646) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697354908) (lf 1117024661869101120) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9003074083391570215076) (lf 8117450174931155845132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1117009265485086804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 84667764465690) (lf 1925325) (lf 1925325)) (node (lf 16175194349) (lf 1071941381092147226) (lf 16175194349) (lf 16175194349))) (node (node (lf 221203) (lf 878294296783290396) (lf 221203) (lf 221203)) (node (lf 131404458745999) (lf 9150368772665060474908) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950549) (lf 16577691740) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 13153992772) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888236557) (lf 1144021519413788718) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 9371954888128416448552) (lf 2023575) (lf 2023575)) (node (lf 17114521759) (lf 8781442887394336833544) (lf 17114521759) (lf 17114521759)) (lf 3244303)) (node (node (lf 106113677910161) (lf 1135033563021803622) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 1144046261780856928) (lf 12953575583) (lf 12953575583)) (node (lf 16175112393) (lf 6051225688587089690638) (lf 16175112393) (lf 16175112393)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 1351843) (lf 954848892573876252) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 12013600776) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 8117360104038119899150) (lf 16846266603) (lf 16846266603))) (node (node (lf 122891) (lf 3416479) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 1080949682676662296) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695887) (lf 1062937480976498720) (lf 1695887) (lf 1695887)) (node (lf 9224480056518695862450) (lf 129753110380576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645553180676) (lf 1116999920575774750) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132504104607913) (lf 9150539909450900865052) (lf 132504104607913) (lf 132504104607913)) (node (lf 12765696388745191374874) (lf 130849870561360) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664527069) (lf 15838740588) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 954870336271843392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416524441) (lf 1144030862041055276) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 639588118269378572) (lf 7181492323) (lf 7181492323)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 963862688898400296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 9396215820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 8781641049076476379150) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105863866925062) (lf 107215269789760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 1135039057694261272) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 882803945067020336) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 8707745998485074772004) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825475609) (lf 131954482937896) (lf 3825475609) (lf 3825475609)) (node (lf 1466515) (lf 9372080982320913285148) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 8781289765007005958152) (lf 68725987057693) (lf 68725987057693)) (lf 70927023808609)) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953542837) (lf 8412724199592309817390) (lf 12953542837) (lf 12953542837)) (node (lf 130307497681061) (lf 8781370831999322030092) (lf 130307497681061) (lf 130307497681061)) (lf 3424553))) (node (node (node (lf 882795696314450053) (lf 3408231) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6912548903) (lf 1008908580776837178) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 98415821193230) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735783) (lf 107762474844186) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97317584773263) (lf 878297595049787416) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879702671) (lf 837755296490553372) (lf 11879702671) (lf 11879702671)) (node (lf 1761491) (lf 107764152664132) (lf 1761491) (lf 1761491)) (node (lf 13872528070710259515448) (lf 8117450194722365145136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957989897477251082) (lf 138551552344108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 1144006672784916520) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 8781370829800298774536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178761)) (node (node (lf 53330676293663) (lf 131956428505155) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 1135039060915486792) (lf 1564735) (lf 1564735)) (node (lf 1612353545167495206) (lf 129751768203276) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3506487))) (node (node (node (lf 9740205152082650513412) (lf 3391859) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 1135024763506229334) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794243) (lf 990890334647713818) (lf 1794243) (lf 1794243)) (node (lf 132507124990128) (lf 7231862355198526914592) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1080962877084827676) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852185) (lf 16577822828) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 13154385988) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069837) (lf 1008913530995081268) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 1144046258022760488) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465285836958) (lf 9127460872) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3178773)) (node (node (lf 106113677893785) (lf 139654084452478) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 9372081021903331885156) (lf 17114325179) (lf 17114325179)) (node (lf 16712081609) (lf 693632413309550606) (lf 16712081609) (lf 16712081609)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1035913685866692636) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 98415418146824) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958123) (lf 8117450176030667472910) (lf 1958123) (lf 1958123))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342749833) (lf 131951596240920) (lf 11342749833) (lf 11342749833)) (node (lf 1513262256791076936) (lf 1112496871106445348) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 1062937480238071840) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 107213658357800) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880040) (lf 9150593952646429409308) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832853147) (lf 8590909520) (lf 14832853147) (lf 14832853147)) (node (lf 1139548161054703836) (lf 120954869743696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34636831121435) (lf 1035935129564659776) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 1135030259721961516) (lf 1531963) (lf 1531963)) (node (lf 59930162520133) (lf 5903651734897633214476) (lf 59930162520133) (lf 59930162520133)) (lf 3211553))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 105562780467244) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 1112510063635562508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135039063399416036) (lf 6051252716781923729434) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113810124972175) (lf 123154966773827) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 756690502258327580) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879364) (lf 11812134960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 129753378816036) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 107214061027372) (lf 10805780631) (lf 10805780631)) (node (lf 12416622757) (lf 954849988058644510) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861148) (lf 7231817306008113594376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889590849)) (node (node (lf 10671579287) (lf 1026937276360065108) (lf 10671579287) (lf 10671579287)) (node (lf 16980074677) (lf 9371954891426951331886) (lf 16980074677) (lf 16980074677)) (node (lf 15906676901) (lf 738667310071709708) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 11342766243) (lf 1008911879311720512) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 806234503587856410) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 882790197950447642) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97317584773257) (lf 954870333587488792) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458762415) (lf 131951864676380) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868629) (lf 135802840416324) (lf 16711868629) (lf 16711868629)) (node (lf 2039993) (lf 129754184122416) (lf 2039993) (lf 2039993))) (node (node (lf 102815008776339) (lf 900827139535339566) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564851) (lf 9297996775047603634216) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 738665111048454152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178765)) (node (node (lf 87046201075363972919820312) (lf 1144037463741677664) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523358271) (lf 9150611997831264501844) (lf 8523358271) (lf 8523358271)) (node (lf 16175128805) (lf 1062926485121794060) (lf 16175128805) (lf 16175128805)) (lf 3440955))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 89462576903014139050622984) (lf 1117015862554853472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738501) (lf 1112479278651703328) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 7231916398394055458848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3556974611) (lf 1026927927893983260) (lf 3556974611) (lf 3556974611)) (node (lf 11215908654132681343016) (lf 9297996768450533867548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711753881) (lf 16577839214) (lf 16711753881) (lf 16711753881)) (node (lf 2072701) (lf 107760730112068) (lf 2072701) (lf 2072701))) (node (node (lf 6241361933) (lf 1135014320561684532) (lf 6241361933) (lf 6241361933)) (node (lf 4362543129) (lf 131953475354668) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313297) (lf 9127854088) (lf 70925010313297) (lf 70925010313297)) (lf 3293461)) (node (node (lf 106113677861009) (lf 702645114417414168) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 12013461584) (lf 1581121) (lf 1581121)) (node (lf 1117024664420122824) (lf 6051252710184853962766) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 1144000076923781148) (lf 55528357404707) (lf 55528357404707)) (node (lf 680003) (lf 1112518859460280328) (lf 680003) (lf 680003)) (node (lf 68726792478821) (lf 129751902421006) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918820095555379332) (lf 107212853870620) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524425) (lf 9150368770466037219352) (lf 12416524425) (lf 12416524425)) (node (lf 5839167571) (lf 90165322604580) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 1071944680835235872) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564830864) (lf 9150611967044938924060) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14698569883) (lf 7231754255613330292744) (lf 14698569883) (lf 14698569883)) (node (lf 14093889002893577470014) (lf 1071977666184069212) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10551816850933027127318) (lf 1144021520621748288) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1414197357163462682) (lf 138554572242988) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 59930162274341) (lf 8117261023746805940236) (lf 59930162274341) (lf 59930162274341)) (lf 3359011))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 1026919682362613922) (lf 123154966773804) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646665) (lf 1112477078420455438) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366860) (lf 8707583863400931000346) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 927837190414786694) (lf 16107724944) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 61026184060943) (lf 7822176177757792567324) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804037) (lf 96765009854512) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 1062939679261327396) (lf 974951) (lf 974951))) (node (node (lf 12416458905) (lf 109964249595948) (lf 12416458905) (lf 12416458905)) (node (lf 466995) (lf 1134993975837818910) (lf 466995) (lf 466995)) (node (lf 121510733455517) (lf 8707556831907562078216) (lf 121510733455517) (lf 121510733455517)) (lf 3195139)) (node (node (lf 12819095695) (lf 1135023667417153620) (lf 12819095695) (lf 12819095695)) (node (lf 16980123805) (lf 9150593965840568942644) (lf 16980123805) (lf 16980123805)) (node (lf 134706081079493) (lf 792710505600253964) (lf 134706081079493) (lf 134706081079493)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 1117002668415320136) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063621130) (lf 882803943590625306) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855513644349823500462) (lf 130852219371546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 792721505079378056) (lf 1116999920173121560) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12819226767) (lf 6862972507520915324956) (lf 12819226767) (lf 12819226767)) (node (lf 15101255833) (lf 2023504) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 1062946276331094064) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983818403986) (lf 1035935128356700206) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 8412724196293774934056) (lf 1564823) (lf 1564823)) (node (lf 17114603727) (lf 7231916385199915925512) (lf 17114603727) (lf 17114603727)) (lf 3293453)) (node (node (lf 88521357631633) (lf 1135032463510175844) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 9150612004428334268512) (lf 4228243487) (lf 4228243487)) (node (lf 16175128777) (lf 8781641047976964751372) (lf 16175128777) (lf 16175128777)) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724719606218145800) (lf 1135032460087623780) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832738445) (lf 12013797408) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 8707655924293503942688) (lf 2007251) (lf 2007251))) (node (node (lf 3557007385) (lf 1144021518205829148) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474381414440) (lf 1080969474154692636) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 2023552) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492573) (lf 14764703824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682651) (lf 954870335869190202) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 1135009369000722476) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088905760) (lf 74775381278728) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3490073)) (node (node (lf 8264866511433774596240) (lf 711654512695427100) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862469153) (lf 738665109102297096) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664419893416) (lf 7231862345302922264590) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3539273))))))
set_option maxRecDepth 524288 in
private def p39198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa82cc20f0479415e00c815ea0ab11cc1555053895e14e27e5c51d02c11d863ef876088b3116422a8fcaa0a315f4711504f897e153a3cdc8650f354136444882ca097185c330502d818e40b400b80bca093185c23a50478a2215ba822c0c10186410e02d80e0a0830b8c81fc6171f0540f602d80c5017940e6211847b009640e281dc117103d40e62de8438a06f016c06580bca06b00bc8135033872e40c630b82aaa05f14740ad502d88fe031c0c4809ea05700bc04b50298b0615ba813c457201d409636486c50ae540862328461203f1b243628568a03b119c16d82130549406e0df83f30185405e335865ea01b062c103500185b202fa7fcc0970eae221c3c1816b1f9521760d890008f773fe4249848708b2115c229857508ca118480b87bb0aee15e47778f0f1e2233fc67d8e9308f606c46e9856f0ad61c94268900d002e0084028805b00c635dc1b4802f027e104c100820502c605f406780951cc23b6c3af87570eb21d6c07382b1106e221c44488771fca217439e87510ee61654314801500de14ac10e8269021a3aec1988242a01b33ec67f846101860b9432c865706d204fc219c44b0dae140c21985f68f77405c7fc8493090e115c2ba846508c240347758eed1dde3ba42be847f1d02370c0d8856f0ad61c94268901b017a030c06780cb056a3b2c6b482b1005e025c3af883710ba1eec314873905f5406e6648ccd002e0084028805b00c635a41b4813f20363b2c06784170409406e01782b1012e1d7c3ac8837111221743a8862700de16541348273203e3aa2806d0171ff2124c243845908ae15d4233846508c211ec23b8f071e12339c6e68ce3201a3c2c2be8e8d036215bc2b5872509a2406c04c875f0eb220dc444885d0f761d4431486270e72165480e80170042014402d80631ae20da409f8413040a033c76a9021204700bc037502184d209cc75a901f866e090a80ec461017a030c06782b505f63b5280dc47708f63734232816302d6396c80cc3a502b9405e2448e131c4611dc2bb8e1ca01b0ac41598ed5201a3ad27e2c1671fd6039c7e2478990ca1e2219cc3390485405610782aaa027011c0435011841e0902807d005012d403616c8f82a0173f8c419500988c6401e197832d0055401679a8628a00704ec041500185c6030a7ffc12903a2021c13482fe9ffb1bdc3144ffb85c602fa7fcc47d08f23ba47fbc5771ddd3fd641b87ba9fe706c42b54ff1902a20d424b84550a693f0601d8fc09fdf00647f6c48101493d7623e8f5c9fd7023401b817101293fa60d581af06d1172e12785ca9fcf15e424e4fe5806e026c79a86269fc720dc42e4fe188f602922b8c04d087515b62b8846b0ad9195623684730ad5193632a864d08e93f7e023844d08753f7603687638ec6221c3a74da39b4605bc73e4fdb8b0a154a404c80908bd3f663f6880c9faf1d843ef88148ea721dc3a94fd5911221627e9c5f10a013f460ba8e4c873b0c8c0a3839c9f9f0c8c1ce4895912e22527e6c35f08313f2e073814c9f933efc04b47ed91121fb27e3c4bf086d3f160a68fc39e6e1d5a7e0c095085a3efe3b087df0fe9224e35f85ca8fcf1f9c3f488928fa7225c3e94fbd8b4e1a3a7ddc11709913ee609e80828f8b0c8c1ed81470d760dfc08887c49f6f04f41004fb589721a3a7d9c6ad0c621c5a7d8c3e708313e9e35d83731f4d3ebe1f9865e903f1aec34b84c90da23ebc40f4f4584f20d2c7a287aa9edf1ac419e47c5833e0d2c7b787908e931d243e2481b911e206a3e3c34b0da21f1c7d7c89710f13eb61be86bb1f591ec643587b090fb21fc43e4fad84fe1b447d5c7b110d622027d4c37d0d760c8434c82231f4f1b4419a8fa58f7e21ea6cbc16d1b2d3e8e0ea87591f4322243cb4f9b87d21062436cf9b02651df643f877c90a321ac428474d8e9a21b433b47bf911e1efa7cfc74d0f8e0d2a3d7c87f0f5d213644b884c9f3b0d2c7a2877a9f371df443f87e29f33174c1b44f978d6a0cf2200c7e108013e56228813d010d1dfe11e85c68e8f1d1c3bf4f9386561b14378868e867b0ca419e43d987b23e4636f839a9f1f11440424f8d88a2021a7c5c22504f13e2644b881e9f0f1b943934f858c223e0e10782a49f033df40844f7f841a099a7bec7f10eeb21943ba4f7b8a2e056a203c3d3080e0d2c7a287e09ef32f1c5f8872d17e53dde025809e9eeb12047b9c04901413dc642d87ef90ee1fba266c6c109993cae0258f2a85930b241a587b51edf21fc3e54f6d809611ec05047b790d61eda7b5c039055a025c7b4c2f91ecf1d6444487b89ecb0b4432f4743812e1d6c3a187ef085d3d8e3ae8f6190ca20c27afc41d0b3e01042174f5d8c2211d27adc60b08e93d663f987a9906e1ea27abc4b30a713d5628c868e9ea70e8c0d381589ea30afc0574f4f8a3a11d2799c0391e66025e0468096815f023c0574f4d859e02fa7a5c02100360a740424f49871610627a3c88f10dd3d1644b87c69e870a3c0424f41825a075279fc29701093cf63ab8f3b910e1d8a79cc13506d13cde44387829e6b217441b875e9e6708bc3d3c75b10ee1e9a41ec83f10793cc61e8839b86460e6a264c49f09913cbe363825b06d13cb624880c29e5711ec21c4f298d8a1964793c2630ba93c961b68f23864208a419a4f2185360a241b445cb8b16172a366c6bb0d99) (ReplayFast.packedGroup 6 0x1e1400a911f041241a23c3c2a5054e08241cb87410f0e054283bc20920ed4536883842ea297039c0a65149827a02228a3c04901391f0e3e187470265451606a8f6ca287189c7b891309eef11ec7bb514180a63d42887c211221d44fe413884ea27b161c2b5513b8daa41ea89cc2b5018544de15a8f82a26b142c0a7513380360a922e2c5b10b8a1a3a898c4b3086144be098806aa25b17447c9512b889e10ea09ac135111d44a641b8646a2433cdc28591210299449e0bb8098a24b12bc29a51239e6e142c0a8912180261f2288fc50b223b039c0a8511b889e0222040c045051e020287bc40f21ed44660178094a22f014c0565115856240aa889c2d9018144461588fe4a21f16ac886c5d10b2543ce06782d909220302110c2210e7943a602980aea10b11b41524fb787ee3eda0a9c00b02a541e61b490638ba6099a7fcc7591fcb00dc04b4fc5812e00040574fc1852e021a105c20b0f453eee00580ac9f4f181415f8648912f1614288848d0add223e143829906d1223602987571e7602ba444c1b1091e40da443c477221521fe248907890ef094412582f890eb00bc8744873811a3f02438c0911f8921be0468fe48e8700ec3a1486b806e3fe2430c2b120691f160e287c490931a647d34847883a43ca422c48d20c520fe3608fba8b971afc2e545cd8d7e17322e7c6bf0b9d10b620e842c88631074218442f883a10ba1ccc3230731132636084c88da71aec36946cf8d761b3a368c6bb0da1132e36084ca8e3f1af438f439f86460e7a0a9c09102a5052e048814a82a302440a8414f8122053a0a6c091029902c604780b0866b0c8419a40ab811e02aa056c08f0159025604680948133023404c409b811a026a3f4c49121091f763f487dc8f671fa43d947958fd21e523c0c7e90f01200643f88008f4321fc3d047df90fe211a3a2c7df0e891e2e3ef878a8ef31f7c3bc476d8fbe1db23e6c8890f99005644480148f4b22243d24825907e20923fec83f0ff91e3641f878c841721ac105482990d621223fdc86b0ff5209e447886e8f9f223c3e7473f911e1cfa40bc88f1119201e44788448fab223c3ea450f912e143a3a5c8970e95016644b80588e8321dc3a044a3910e128a3e4c8870f911cf6443873c900b221c430467790ea19da401c8730ced200643886768a1f209c28747cf9052143a251c8170945117e402845e8f9b200c22f47cb900e117a3e4c80108bd0d2e3e7834a8f471f341a547a18f960d2a3cfc7c90695082e3d1820a8e971e7c105473f8f42082a02cc74b00b1005639f80148e8b1d1400a47418e82005239ec73d0029442e02384389fbf108c7ef4f878d8a3e1a2b8c4230ae11c9e3628726895b10942564437884610da079c32f01e53c9e3638f268bab1b1c2ea4f258d463c922c9c4270b2510d62118434887b108c21e443b884610ea21cc4230871435624890d49e57108c7955109895e153a7fcc08d1ff1441e3f68750a1f3107487c842ca20b1654881c291048143462c4904e8a2b1454868510186262b5a827c477209d1dce43b8773021143fe230846b0a9d219e37b8550906f20dc43350fd8b5216e43474ff3891e14442c28ff28437086c08350fb89220b6432f50018922400287cc10100d943de20b90eca1eb035c86dc45121b543ce01d82b30b3e1d0a878c08f0ea21d9403680ad025206440ff50ed80ba43b2877c0d508fe062405150df81a2437a876c05f06d143ae3028648a1d3408c036837b1e89439e2ca862ca1cb0d2c3e5887f0f6a0b1a871c48d0a2216142b550e19ee2189a86fc47f03124376021809e8eab1f7c3aa4f7b82fe3dea86dc13d01170a74044c089002e022a86cc42308ee12fc0268436a1af185c16882a49e8f0d2c33b8f470f91091e14a8368847f091c00d823ea1ab018c17280bea1a706d41b450d18a261a3a867c1831ef6006405250cd88a2020a865c29f06d11f461a587e90fa11e164448784a0cb186483250c986d2018c16d80c29f4314dc0ee882d9f4220b2863c6010bfe16442ea50c5808a0a5c1234fc7884611dc22780471f8d430e3a8875991121d62860c42508e942fe211804d087142f6096806c90cb264c4cf872f133520c641888650fe142ee00f80bc9ecf3d9c17f50b996e22d943978b74a16f3d9c17d50b58dae140a859c2df06d142c61718f2ca15f15ec29b50ad85c6185c15247838f060424443876ea157186c34750a9841e0aa2853c617054d1ef63ef87bca02b185c80a486f90de19da852c01f02c1428e0108240a0f30b8c30b90788f2720fc3c950a1856a0644822509fa11a1a3a84ec535209a203242cc8591112203284bc42308ee41223b8c477212d01ce444877080e301cc0008070a12f108c84b854ca1371d7484cc79b03b9425e26284bd20f94256086909390ee1dca848c037007e370a41dc87d1075423e3c188870fd5208643f8820a11b109c30c8474a117186c844c6190d1d421e02d80c5017d4216171904aa10714447ed508180b6010c0628084a0ff20543cec7df0f3941f623a907b8c2a184c3475079855600840615077872e0aaa83ac423008e113421c507385f6076415a8191018541c60d4902ea0df146c30a8474a0db167c759506b804e11d2834c3970551419e28e815ca0cb085415550638e4a15ba830c0490149417e213868ea0bb083c151505b825a)) (q (ReplayFast.packedGroup 6 0x1dac04b80010159219e01d80970eb220343ad87ef08ca10b424e8499095e15d44339026a5df119c23292ed874a057c975c02505514ba601b817701294b9e7ec842ca5cb05bc971c03b0129458620e803b096605dc04a87570eb61d743e487ef1ec24582925c12d02ca039c084876f1e763cdc92552e1874a057a922c48124894b7e2489086a5bb093c13e463f8d2a1b3231bc63708ce18fa96dc0691f590976015900704ba0da2374c111039a04ca373c6e70dd211d296cc42308ee11d296bc47f0312153a96ac6e50e2d4b4e34c86d0a5a31b8c7e752cf8d3a14c43824f8787e6195c7c344038e5a0f5c20152cd87aa100a326c64d0e4d4b2e22b92c9901e1262963c48909324a5c05752c58c1618ea8adc51122b5440e026820f0b7a440a961c03925830acc04b52bf8aee1252952c17b25494af62a785570a0a1bdc3e488570c514aee32a856907ea1c9a95cc227066a09e495bc7b10f811eb613c87ad0b454ad606781b1040946a633591a8a56711cc31c47ad900e1eb2958c4730a9d43e601a880d101e1d643f6875321f2025285ec03121794abe9568fd725254ab601792ab82ea0252954c6f70aea1532953c13f026e0da2952c1a903fd4a8e8b5874ea54305bc2858534a53f1b0c2fc51c98c7e18e437391c8a53b16d48c2529b891e06c405e5299809a16f421e52978eda205294ac19501594a4e2bc8496a5231d5440a51e9805e47a2947cfd701294a36017928b8c4e3cd404b52899fae025a943c50b0f9943ce0d890f2a30706c48c141c7838e0bea942c01f010d4a0e0699146a37f182c3304aa584462a92894c617237d1f2e89487caa5030034037527f8b2a1bdc31e527d8b6a112c795527b889616547955279890202827accf59045d49ce0649272a4ef09a418c5275837a02f2939c2cf014202fc233927180420a92926c51b249949be28d85190b5949b628d8474a4d701042cf8430a4d31f4c1cd526788a202228ccc44f233149962479263837e40f2930c2bf0161497e02192449ea3122c7a8525d8dfe15ec29d525b86e61b3a866c0c500b6010c86652598fe21fd43ba875524ab495408452578aa6153c35786e70d1d4956005806c87df1bc41f78726900720f4401525387ee0c72883c053007e42f48839171807e45c2928c19103a9493e30d91808b5b16b42df868ea2270324889524d8c3611d2925c053240949260188053217a1d443a787851e76481207ec0fd0465491e025847b248b034c0505243809611ec25f844b086d49062cf91faa47f160c2a6523d88fa18e291dc1bf208948a602d9228a47304a404350cb8516432a91bc14102720da291ac141027242ca919c5111eb948c63bc8834a45f10ac4ca522d818642ce16d90b2a45706f40df83689e87011402d80cd1e8548a60668f4ca44f1d44912c7592231488e11b802aa44316f42b8521f825a480a90ec6050c8d1f763ee8676a43705c490cc60510dd086e10d873ca3d305c48f4521785ce411290ac06100c60da2909c3ab02c1434e0dc90d2a423472c23a51e9a3d20252907c083241e021a8b4c50b032a45a40a6520f853a0372906cf9f0f5609fa905c3ab075a1c9a904c6610bae1992903c5b5086948160ca84590159480e0738108a40319b431c44ad899e12b28ffd1ed0ec947f60568f3d012947ee3028626a3f31bdc31651f78c0a18928fac0e302c147ce3058f4ea3e3014c03651efa39a02528f6c7591fd547ae30b8f4ea3d31d6c3a990bca3cf0fac17451e5854a006c05251e3890241828f0c48123bf035405151dd9f7e44c28edc7750eb947661568096a3af08542c9422184420432045c0d70115475616582a49f6f06447db51d39f3e1dec09950378196124486a8fe9206d4746065805b1ff712447fd51cf8b1207fa8e6cfbf085d472e30791c98c1a1a3a8e3c223157d471637b8532a387183c3069180a3831454347860f08e946ce24886670c1616dc8d951bf85c60aaa8dec595085d46ee211847908e946e629083ad02bd468e20e91a2a36f09a403750bf88f242fa3b1d1870ec601aa8dac025048142fe2e190bea367443c86051b1855a09cc8d7d02b2186408a8d6c61105490bd61ea82f4a357147c34751a9819e43cc16c90d5035e06ac7f48f21082e0c728d3c2e31f09430623e86350e1e1c2428a90c10d1d46960b5914aa34705dc2598872a2830ab48158f3d22814686240919f80860344050519d896604228cdc29d0cda0c628bcc20f052e45e28ccc4790b6a442a8cbc61122e546563ac809aa3270fdc102519184e63daa7dec5b31f792146230846d0c711e8e42887a2a31f0ad417c518d817a01841b4518b8c1619a431c51898cda18ea8c3c48b2281461630586670c71460e247856ea30312ec261868e9e73142c0a8413b82763ce28bfc7f522fb1d8404a517b887e3ee28bcc04522ef16dc1205175856a3e128b9c4790cda16d431c5171896610b28afd15f22d9450e01f9142a2df161c2b7516d81ce05b40a6411f86d2047c091802aa2d73cec05651698f121da40565167897e10da8b2c6ff0c59458e06a90d7003602728b0d1310c3f187c29c515fa11e44c28aec439086e12ec35985a90d1d3d3e2468f4ea2b7123423a5159815e455e3b58ff505f1455615a80aea2a7113421b5151889e020a8a7c6ff0c5141a6073850b011e1e1c15a80af0eca) (q (ReplayFast.packedGroup 6 0xafc7b554859f7e449aa41d237010d5206158947fa8023f5ca114fb980b6032c7dc547d901a4cea22cc16508b151ee43e87d6a8f300a41525477a6723d7aa3ad33922e151ce15a90e8a8e3430c03850f180a643c2a37c16b012948f6308923ca8db1d344458704a0bf109482f546b8e9a222a92ac0c92001125e22a84968ef315e42208035096604b40b98ff10eaa1de492a5469889640e2901c165240541f68268fd50a6a1174313453d884612f429e907ca49f108c23a908d249d49de15a92769ecb185c3358f64a8cf145c0bf90d0a8cb16d49d9537188fe4dc27accf59085d496e02584bf2731198e156809a8cbb198c236865c9f4b51447d2925aa8c713442b547e785a240fa201c6db0fce100aa30c6df0e09517e0b5816d1bb9516634d9458a8bb1a54a2dc37d0d9d516631186df0e054b361be86d290db04441bb886d2599515e2a383c2a8ab01a413f5453849a09e23f3c7e70e05514634c8334a89f05ac6f9544d851e0902a25c6db0e3d5126244931fa63e4462a23c7bf0669511636787052887205c43d53eb89164faaa20c81309354b0601d92c11f7e49aa3d3c7a7046550fe2c28200a44f1b8c38f4383805e014c913806e84730e0c35a8239067950f60888132a87716548f751958eca00bc8ca5433a8660532a1cc05500ae1e82a1bc0e7021950d6089811101d650ce22a80aca8631d4c035542f8e2a18eaa16c8b9005550ae0b881d8a853098c1745427871e0da2a12c18d0aa5508e0ba8098a5bf0b8c96f5421808a0cdc149823ca83f15d42b7541d85f20dd417d541b831a4182a0cc03923b1505e28b92e0a82b1c4c34750198a2e061480c541381ce052aa08c3b5076e154aa07c36921660e84151540d84e60ab417f540b891250262bb93c8a70715ec1ff938281d703ac088814ca80f21ec3685405848a17a411e5403866e0a5411e5157a30e0afc8ab54018af2126a9ffc39720b94ff632b866e9e8305cc7a053fb8066416e139905aa7f30d8c150502d891e06c4816539f825a4e7a9fbc6170cc94fd614f8088a7d74fac05753f381ae45229f8c46705514fbe238802aa7db47b424c419980aa066405652a3a54601b28f6d1ed1019428e00b90a2a7d71dac41b8648a7d3011480853e785464f96012815ea7c706449f0c1290aea0812948c48900a61264948806ea7bf123c05f53dd8a1606540a753db82c2009415153d99fd202ea9ebc2bf27ab3da404c53d38a1621aa9e8c75925d1403620a900c834703b40d1815aa79f061c04e53cd8506083411e45c18c224ec22d7c5c10b5e1a3a9e5c3b7047d4f2697a92e88f7712643dd849ca567119495953c7808e10ea95fc48722e23f6495f53c586460f6c3e853c3849e4f062c585cca02f124416c9016a77f121c24d53bd874a0a9a835c521075241aa9ddc60b08fa456a44cc8990e3d49ce2db84812309421606482cf24e6028400b801b210a02fa939c2cf08c2119c89992728423090411f821106761a3a9dcc48101454ede28581690299454e021847b22a54c1e01a84410859498e8439263260d4ed601d842ca767112c25f936ca763083c1d282a8a75f11f4239862f0aa94eb637b8624a7570ac404b53a988ae4e9e1598626a213058c88453a58eaa01c29d1c2b1204d4e862db8636a2fb14dc8be8834a73f09cc038539d88220c5a9cdd31101314e6623d8436a72f01ec1c78142a72b06ec0b053938a224342964c053091201b43a992c8a723221436850f98912014c87c8498a71f014c8f4538d809610f29c5c291047d4e2613c8fab0da14e1e1078244a70b203424d5383825a07729c0c759101a12727a3c58b1e8d4dfe0b392e2a6fb1d4c407849ca6f70c4c300506ba0d6057a9bcc441092d4dde2438498a5af162496b5375832a052a9b9c489092d4dc628881830a9d4dbe28892d6a6db11dc21a536b941a283c2158a1494b7296c531842b14e14da634b86cea6cf11fc0c680a4a6cb1aec1bf81110f414d8e2e2804d08794d260738037269205429b0c18b07914d7e01a914d26b9046608e811900554d76220803500d94d6e01d8096a6b31224057535789123f760298fdd015d4d5616e82e106d14d4e2d485d123ad4d463ac880d093149a636f83db24d221e29a7c6c90d8613f28f7c03b23dd4d3619682150a294d2e2e8865ea6931e243ae809aa68f1b1c3628664a68b1adc19e40ab80a602aa1f6c3f107da40c29a1c4c10a294d0644a8838a67f0bc41268406a67b1224058533b8912126299ccfd90931496e34c925aa66f1f4c445533580763f2421653338912382a998c47308d64cbe36386c50cb54cb6019932b80a601ba994c47308ca029400d82a8a64f014c9634743883a1d0a992d0ed010d4c8e00c8017024d4c8630284870f914c7e029916b0ead4c7624e8627087e165421d531b82fa4bba98cc2b10c514c5e0c8856aa62b010c0688082a62705dc97493119ec614d2987c80d0fda45c22abc489222d15462a884650aad49260b29248a61b059c1588098a617119c15541238246046c041530980764aaa983c083010a096491b524580864912982c18d01454c0e00c809ea00b401404d5301859e4bfe20a831aa2db142c8b652fd8c220aa297dc8310a714be63c58834a5ef10b44188534a5eb3f5c24d52f3805e014c87480ad204601b41ef811105da093443a52f18ebe) (ReplayFast.packedGroup 6 0x159ca6085d30cc9546e2479519208a0b9c1729236aa330a5c02d81bf016a53f491b5217a42e021aa8bc20f29fd54566e5950b891e498a0a6c41d0882053469091ab1ae6415c69c950b29c235d4a878d7123b23554a89d26b2a2312bca84550f8122142ca00950da642202aa85cd7305c6185c7c18d5524d612bca8484b31ae154262c1847f0a2206342a74247850a091aa83d4012242202aa0fc605101a218ca0f550581da0582382c3ff1aed0536247843f24c6369c6e78dbd246a05346e887051b6a49047f18813100354049df4705887e123c9318d9b0852369c02d8045052e083c0438141027248ec859909102ca039c82281910e0a10c489884af1b9a160c288880110ae3cdc0a583970545200630286250dee40742a64705841e011422cc5950481053621f848f24c648d46cd8dbd1b9e369c6178c2b2a0a36d4935859f055e0b8c822819102ca039c25984b509621164313862d08ae11743038609029a20043c488911022126c2be870488b3215c7f18f3710261164a815505887e123c931805b008a0a5c043814102720b8ca7e923aaa07126ca80c57d1ba548d621f848f24c636f46e781bb0a3a411415a82e31ba2121c30292351b6a490442b8fe3100a204ca0fc64909361c64a0f523580b610fc0228297246a021aa7fc3a5054553f62e98f7ea42f050491b90d3242d53ee2598534a65353ec17f5057874a0604977932920ae0292a7dcfd50f7153e63ea879ea4770da4859923aa9ef0e941e454f58b3e0abc31354f3a4ae11d2931c05b018a010c93154f1a686153c3898514a687154c9a18550a9df016c022900686370b5406083e7063538f60b5817102ee38f2911c23b244553b611f83bd063d46d600c91b4a9d70ca41968244a36f01448db90a2a9d33d8c04d527580c249d2852c1bb214a3cb2a73c6c50d9206c42b954e588ca11cc31d54e3834a05729d7c47d0c6e4ebc31e508fa2e2423c8b654e1890e35d2a5ac41705360c7aa42d48522e152c601d9289a51212626a8cd510aee352aa4fc6110c7151468b88e8ca383121c74851ab8882351a27ec5610ace13f2119c47d0e2a08cca17509588fa4702661c331194f04b485e800b020d326633693a098ab0a34a644767890e3c221a4c32f0656057a1a3c4af27350cfe29091aa80b301648418ca6846711cc2a94059a9621654a5a8059197608cc2db8c9e80b31654a5a876706920cfc193834706460c94190803b083a023465982331932330c3ab875b0eb23cdc39e90930fde2034217844100b231543bd816b020e052c0a88133039a115424d4cc38b2a08cc01d809518aa059c6614c558b6e315264cc5950466170464c4cc38b6e31ca653d4b1296a329ca4f859504664254a284ca7a9621654a5a8cc30466170484a8ca6a9bf09141db863ca9bb10b4a6dcfd90939529630894a4a9b300940ac4cc3a12a330aa4fcc5b293e330aa58d4b1295311f4a5454d78c2218f2a6ac46529a711cc31e54d1a5ea0252a67c48f03620302a66c01d005208f2a65c48f0185532619b823ea98f1184236863ca98b47b424e518d9fd24632a61c4b90aa95306364812506d14a7e363929ea97f428c06154bd82e247ba841c47d0e2a062c84154bb900a202aa5cc16b029551462db8ca6a837165437b8636a7bb4c247ebcfd7280104d606b81349eb301047ac44038e5a100a99fc375267d4576225915ca40b0594902516982d245a28afc03f22bd448e0489122a24302448904fc589123f12436c1cb10d94d7e220935ea69305ac9a44fa586e63e929e6c16927b94f2e34a86d0a49700c4925474b864a1d2a39fc3250e7d128e20f84a2a26300fc8984849864221229ccc37328a14e3602293cca6a703549e7522787ba489a9a2c61926a54c1623f9304a5a70dcc96952d187ba4b42256c5190959444e2489112a23f05b488f50e1a1c210ba80dc48f2035476623f941aa3af1844854510f80964e6260ec47b2719301630c91d697ff0e149a247a78c26443a3b3c7a70c2200ec20e94b5183a11f438a863d0c7616542db866719e23014119876717fd3016602949919753076a5a87a70c22425401d841d011e0c9c1928cc3183a014c3b3873d19e21d5c3a7866723b252e4653806f0b6e42a413493cb0c6d52e62208d00a96f1a3c19d82448f4f52d43089179296211f438a863d0b2a1e9a119c03b04651e9e01d8325064232cc64c82ad0f4e4762a59d4b3093152d6308866d296250be23e942ea9673f6421754b1a12a3382a57c3ff05f552b61f282e8a9571c54a4854a98c221c5431e52018b2a4802119d1d9055a1d7c3d48232a94f0a5c04454a5874a4bac0ac4767811e0c9c1928053230e1d043b354a3856608caa50c2d10635527e0b792e51f863ce2a4ec2d127793ce619383231e713ebe7d7865aa89b0114a2641a7834e103c101509580760c9c19092e9096642528eec03b23ba4ba29dac577093508ce1928321007208ca84ac177212a1d6a884d3b522124b8aa4dc41d10e55266244841d011e0c9c1928053088200d424c87451029525e259926aa92b11ec7b94fe180963f82987c12d020d4a4e9879292a4830abc92054938a2248faa48c517030a15527a9c17d1ea504d6a488083026a0212a48c05f00ba04ec4478088a91b06a4a46548f87420b34151548d8a3a05f40ad548b8c2252261d082a6a90f)))) (q (q (ReplayFast.packedGroup 6 0x3f8c4078625092a1bdc2ba9424aa63121c94954eba45a324c8208e791db615f424e9411901a1fb47af8ea2a7ef1de476a523b899e1a3a916ced7192748ec91692cb192639c2932d2cb1ce148ee649923b26ee48fe8208e90a47720343f691d928a148b67478c93992648b491d9265247d4e3682b8e40a4cb4b2c3bc8eb4a47f48fc7f38f06a47f203c3a9939f0ef23b1291dd22d24764b2c91f849d24c715f475d523f992648fc406523ba45a324c096923b0ea248fe3f69511260d48ee03882731d6d48b6649904123b248b49bb8fe71e11076e0c881daa45b00d440687ed085e16544078753237b04b480480709a9714142b74c939826324c6a68d4b259635026a5d1d91a9641046a79171210f1fbc4079376a07b0244aa14c93992635cc965903d210d42f60c8814ea10f12742be8d5ca07b00fc965880d0fda10b48b884af2a123562649cc93208240f4a708498a07b20343f691d9207a121c8b88d82a07b00fc81e50818c0a18a281ec80d1026202c8ec88370fda10bc2ca804929d610748b88d830c0a083c6c2868520ae0a1469e940f012201849908505091e06f4268857301861c6415a8648a03b16546c2500984d236160249010995b144437b923e99531e9c3474c93a08236149bb880d0fda45c48ec8d8081f303e439e4c7780a202fa62ccdbd18b205348488dce98b3369c247814d18b241046e89377101e1d4c63b815501c202f40c8814d208231646e89377102a1e7409695351ba531de02890bc98b305546904295852a0cdca01823f005a46f22e5c827109e172a52ec84d10f21b42342c20f066e09120aac14d14ba055461a8d0b19821a146528f5f21021fca342c043018a1a141b3901c82ab29740a690091972010c062868506ce016c6778d0918b2324c302953702aa31da62cccef1a121a141b3903d18b2115c243953719593166021841d093220343f68f5f195a415c62c93672a1e32a281ec043018a407602d8155841e451c050846108c640f4015815501e540266188a5c9a13124436286c7197b0b8c9fb4a5d94ba34246df8043197a016c2479265210e0b6ca9d94829a1329740a68d09203a40242478451245948d674c95411ce548b6021805b0852498c340868d200e54c4650501d94ba40746db8d09029a3d7c3f98fe3248237643f58f3708a248d4a9b501d808a016c80e84511e7d407652e8c331b52016c0a6848f1f8204a40a08139007e40746ea84b322e205cc3f88775021e48ec198938ca03b016c7e0813902820a5c80e848f186648b280ec5830a22011461980b5037e48dc106901d0546504411e4fc1808a11447e04d0994ba375c6848f8caa87142c99055418c0a54da866cfe30c594026866954100b60314021814102720b7c8045541a10e11b47c1553f8b3e548a804c2db20120da2a9ec0ed005554ee062848f24ca49d486555399f561b3aa9bc0410b3e0abc870553587fe15f40ed553386520cb412155318b8e167c4d35009a0120282a96c4b329b93e36247953094bb05347c680c508a254b4248866f14b954c62289262aa5f121c786552d8086031402d92631162401a7c6cf8d1b9d54a602d90b085270a4c14183689f1b3e346de55198cde17ea7c6c14d1f1a42469658db49f1b05347c682e32121520e22894829f1b05347c690919ba24ddc107880d0fda0a5c0228429212211642174f8d80b6124479680bf052e0114616805b2a323e32965cf5f0082167c15787ef25964382a91c60521c11dbe012823c829b05343b78cdf2a2b1104609476f8ede0532840cfe324824b7c688476f887e1a0c33c8429186233bc65c80c521020a5c2e38c9d0b3e0abc520414daa2a548c3b7814d0fe21dd43f987a91fc63b4c78095292a5654b401a8eb30b3e0abc139822f0c2e0b8c10482a4aa5b3f8c6ab859f055e47946bc91651afd4796171861723c954ae78192411d6554a66b78e8b20ae39648ec8eff233b05a401a812d01ce467285dc48f037642ec0b055238ede10fca8a95231a12542aa91c43f2a2a42043b782970086016c0a687f31fc6548c65e9007194211a4920908705c63432a91c43f2a1654563b78dcaa46b123c6198da908ba180c17181b5208a367490bc191229705948a541b589220b8c822805b037206d486583a50556006c10992168edf05343f7880f0fe63f8c220876f235634846b98d61246a3554a7a8457297f126c994c57d1aed48d622091ab20825384a0091d91ae1487e28595228edf1dbc21f950b0ede05343f7880f0fe21dd43f98fe31b4e373c6de92351b36487c6da94f508ae540a90fc4291b4e016c21f8045052e021c094909102ca039c083833120b105360a68cdb0edf10fc2208c0f0d1a1a04214805b185a33ac06280432102401c14b8c9b0b8e0e8e2cf88ba829b0534a8a8dcb1e0235bc74595131dfe0e8c72c8ed30ede3acc139859f055e3c143bbc3ff265245923b7c4b302d2142c01a848f08621dbc3118539105e424c90f476f8b2a05a4285812d01ce04243bb876f21263fd479b882f22da14d40c881cf05fe0bec13482b5297d0e8ea898eff037612cc898926b0b2a0e8c759552783ba20b429d5513a3b2544c7595525a4d63aca1d1c51d0302419c0ad83a301da091c8da51e588fe06348f2552382d214d2a8ac43f029a5452a90c2e7037e3cb2a8fc21320c5547628184fb0dae) (q (ReplayFast.packedGroup 6 0x53602d80eb0076408c9d58759101a1d7c7f182b119ea10fc04990a10b3e53d492093a908ba180c24d92631d22320c63f82e3036a3cb40a68e38a4c733d421f80eb0afa3c4402d809319fe33ec17181b51e5a053473050a181d600ec81193ab0eb220343ae879b0ebe3fd467a843f214250ac7388eb924c64efaa15c0eb19ea10fc811803b27561d7c7f18ff50eba1e6c85082b1008a0a5ca158e9123f654be2ca9010a857016c7e08139028204a414b804501d633d421f902300764eac3af8fe31fea1d743cd90a10eb6424c3ab8f370562083ca15845923f550ae247803b012633dc67990b302e241140c881bb1cbe452c073845d021210ac31350a180b60ac404990a11ce23aec2be83ff05f60ad4a158f2ca143123c02d8fc1025255148508c8318fe546a850c3ff2a6a428417d502399ea11046b980eb20460ab402d8e8f19d633bc75b80451f820a5c107823d028204e412090b3281e3dfc15181710bae0ed457282ed1589408e075803b012e1d64406953b1d1e54bc811553b99ea03ac01d953b055a5502a9dc0970ebe1d743ac8ff50f3620342488e8f2046124ca9d83ff1e1d54ee747809305f60ad4822942b832250aaa8dc05b2a35408e24d857d1e1d33d607590232a923b5c67a953b108e350c24c880d0eb24464751954b2aaf05ac7244cf599ea408c6b0554981d6408caa48ed72a77211c932d0411d4546de2be8edaa04703ac01d90230562211c9d593350eb212bc4068499093a4e8c2ba86f70a5646dc932954d1d69499607591b7204600ec9d58759101a1274423926324c946de075902300764eac3ac880d093a0ac499a8499274614ac37b857526ee1d6c3a9875f1fea12bc3a1859519ea54ec8db954d1e1146de37b85752a9a35c40d88f0b0e720bec15a91b71e5955360c58550aa7703ac8118cf50126038401d93ab0eb2203424e82b1266a12649d1852b0eb61d4c3af8ff5095e1d0c2ca84852a761154aa695559d1a554e2be8f0aaa9b1bdc2ba8551030a46dc05e80bf03220ad417d87391d2621c4730553ba652351a811c0eb19ea54ecaa69022aaa30ab475b50239ae63adc13994191ed61d6c15a87532046553e02893f6aa9b54ec07590412a5e00ec24c880d0eb202540b58e5d2a9706949fa554787020da267ac88901d633d476b95472a9339e4aa18ed8aa8f016c04988471d4632e465a84512a373f04a8d8f3ea8d716543a14cf581d600eca9d884705624eac3a193350eb2166c2cb84af101a4ddc24c849d08aa4e8c2ba86f70a56551c7488cf119ea1d9c2be8551030a397c258934928c21b7ca3555478126551c9318e70aa8f114402d8f3f1f8255142be8c8318fe546aaa2c05b1f82114479f8cfb19fe546aa9dc0eb2a763a3c7869543a3da4ddaa9dc0eb1d1e54ec4068759283255068208eb6aa773c3ca9bc57d09393cfe0228f3eaa631b5c28050cfa6624092435c29f037e06f424a414d832221aa075c0eb219e05328afc50b22bd544e02493cea9d701147dc54bb8b0a144442254259fc647eaa08cd0d1a2242ca9fbc48f0362030a0a6c14d1b954fd69d883a502fa11cc0ae4ff3877a080219cc06300c200842c381b10f4e12447f98511099e15bc422872106d2091c34785bb06714dc68f292f922d9402e805862ca4b349648b852818b2a17e292cc7f1246b3d848f2c50b096605b429a414d81d60534867c0c7219e005c94d50cf818e4f3a848c6c90d8a15b27bec6f7095e154262cc0c705c6533a0a6c0eb029a110462c4c93a19604ec0444a93819604f45494c5991123482554d4bb21d505360a68dbc95274fd481b46598aee12720a6c14d1b9a1964406849d10bb15dc6e946598fda45c46e6414d829a03ac2c48dcf0cb201840318a93090e37446188c2d031606c4288884506d24a9c42e4a93a59636d401a8499101e1d4c40687ed085e16548db4659a12219642438dd1090a16240d88ff30a22409406184d1108a0b9461692a706d2062c42ec4130401196624c8813106e196442e4a898dae0da242ec589091e06c428880c30ade0ad438c90eb1ba1196601a8499101a1fb42178595092216240d88ff30a22409406184d10ade211417286590cae30b462c4841891e21720a6c14d1a411e560d28f7a892b0a2c22890cb298205563618500829b2224075c14d02aa12546498d6f01d639ec3ca88411dba354c82b8e4a908311fc4208e4b0376433a420cedf1d4a3d7c3f88775006a04b40b280e72a2204223cac0eb1cf635bc8ec8d671db9072637b855081d707246b78f01006a029c5448e9501d6415c71d40eba2e21fc47b087750fd63cdc259816d01ce142c847911f021214d429c80eb07b61bfc0d085810f2a2102544d1d923ca48d20e4cd6f1e023d642478f7d24b2390c0dd851d025a359c75e858303064dc42b584d509b22a4c55481c9151149666b791d91ace3bfa916c5d10cb53df66b78f011efa354c77f4f7da3b23df27acc0351ebe167c15782730fea3d643aa92809efb04b4a8987f50eaa01c41398eb29acf00d40969171096605cc92c4d53a2e23df48ce4c93892a372a62cc369048e1b5c2fc449582aa053462c8c9329d612546a1c4871db11256649922d092a504424c4495992648b4a7591d9092a51d473e4495a7ee350c6b395311aca121c3028511092a47646a9449588fe3d7c2cf87f30fde) (ReplayFast.packedGroup 6 0x523c16591a3254e38c4a95c589201954661489518aa3b115ca58532380764c8c99382b5082a0c52651cd572a7e35f264fc03b2056211c64f8ca310ea3b02a8dc6050fce38a289bd02b218647c278dd02b204e1d7c3ab8fe31e7644dc3144d139afe344c68b8f1b10ea40aaa8cc415063d452621f80d7051e4522a8ac489251153ae0d4817d074a419a43ac48b00a61d5c3ad8f3b0ea602b4057887500d9507ea0f8206a8e318143f38d7ca4e300ec81580530eae1d6c79d875300da01bc094826924e150ae6228c47059a40340c58369283f046c1015413a90a3c5219fc33f02c150460d493f4a27f1b8489f52e7a5ce12629ecd1a31c494ca601d9327056a0c5c991c26925214a2e0c8916a95534ddc2438aa88b2318042ff85910b8d44de301913721d149c6102831d03220ad405552658322080243ac11107be0b0443a52638eb21fb48844fb589823ed290ec175215f1bfc85751b78d7a1afc32250ab8a2e06142a9506585564194855516f8c0a4a2a850c595208b0a5c8084fe9890e4a2268ac8471aad1cfe37b954c8e3f09cca389418857b1474852414d866208fa075c4511e7d03a60a68ed301d63fa40a68d151e0600ec9d5875f1fc6490475982b123f61c7c822875b21263fd4850842b01d21154107954b1cb205ac073934902120e5c034918f054503a60758fe9056200ec9d5875f1fc6053468a8f0323f641148508605263249042cb859b0b2a337466c871f0eb61d4c41b8ff50eae023420e87c90dba45bc17c82b505720af4aa7806b026204ac3cf88270e7e03a439e516f81d6023420e814d1e0618143e48505087e09a4a8c85c90c8a1c6424781b122dd46ae107818b054a119c2a950a18c0a00ec9d5875f1fc64c6437b82b1266a52142578eff20b71624aa6471f829a1c7c6b7504581d600ec7f493ab0ebe3f8c68a814d2a561c7c0a68d151ade3a2c78180eb1fd20ac401d93ab0ebe3f8c8fd85950eb6424c3a9812d02e2329c215810f02120cc4005904500d5329e0968ca700e20cc4822c269047d345668a90338c2e0b8c93893f6872b1b5c1ca503182ee1bfc8024ff383163fccaa640f981f201b268ac0eb0e3e024c0708ffb208203ac01d8fe9029a4eac3ad87530042014468a8e8b20b63aca68ac0eb0076053438f93ab0eae3cdc24880931a9205c417190311a2a41141cb8e590322504a811c0e11ff51d2e3a588430b451c7e444871e9a2b0e94818471f829a1c7c7454c6990be1d84a0c486b87fe077238fc0eb00763fa49d5875f1fc60534049871f10d6050409c952918d2123c8228eb324825042634c0eb029a3fa438f886b2a5200ec9d5875f1fc604e40a082b10126123c8228c690b2a47eca084c69852e04e40a084512a321b1c793868d216521ae01d93ab0ebe3fd47f182b100b6024c7e09529091e411415a94af1d66490478d471f81d600ec7f493ab0eba1e6c0a681910e3e04a40b881d310d60ffc0a680eb037e34548368595008a0a5ca998c689a2b00ec9d5875f1fc60ac48fd8f1a98d30a5c02284510b2a54643639237041b0834120486b825206440e983ff0272016c0df8d191a2a432c91b82e52a3d1c7e7f4871f01d6016c7e08191029a06ec759803b27561d5c79b875f1fc649044358e668e3f03ac7f4814d0e3d21ae8a5845d29e91c7e0b8805b1f82064401d93ab0eba1e6c3ad87ef0ebe1ea415881bd037e1c7c1348c690b3e49ac11a810303aa074c2ba83ff1a2a21aa634cca1194a432a38fc1bf037605c4248805b1f820644228803b27561d6c3f787571e6e022404380b50036408c2cf926b23ba12bc38f8e630c2e160c634951ca0471c7c7214fe9829a3c026a1c51702c133d626893228e3f039c819814a829b33d4220814d1ac21c7c0a68cf5087e03ac76b8ed9197232d46a18605204653ac065813d1d4602242cf82b305160a7c43791431fd2058c8e78ed4a04739e47f58f698eb220348db849a9527167c9d3471f829a33d421f8cb9196a2a4c38f47958566499238fc0eb19ea053473c8cb519723b5c320843f0076024ca8d8ea30b3e0acc04b875f0eb23f8c40686272752117430192630935124e35685c686731c7c9a0857e83570cdc1ca414d81d633d421f814d0356110401d8d7305624eac3af875b0eb23f8c3f7880d09260ce46aa859f24d618b49d484af0dee126c2ba852b2a9a35c2249c03b27561d64406875f106e3f8c3ab82b1011a1074a708d750936181499091fb0aea18a436e859b0b2e14946b885050c0a3044606848f0362507c2b782b505721c649fb8645003e4f043ca884f1a721434413433981d633d40a6843f0356110401d8d7327561d64406875d1ec21d7c7f182b1181e545417193f7002e0ce46b8817709663da422a84930a693da6046849b22c211742928628835753ac065813d03560222382cf69275506ae134813d0196016c01d870505624eac3af87591fc63fd440682f9056a02fc05d8485092206bc0d5849b0aea0a7c24a8cf32482326a382c2690196016c75b8ceb19de3dac145829f056a4f620dac487243905360a680eb0076408c9d58759101a1d7c7f18cf508821c146aa859f275206d424d4705829a33d4075902301260384220803b27561d6440691ab091e1d7c7fa8fe3056206d424d84570c4e165438282fb05fe0ad413490a3017d06d622093292355))) (q (ReplayFast.packedGroup 6 0x542554cd130f9702ac22082910076107469387cb1e061104046848b1dfe47748b085950a1646d4a468e588f973c0c2c4818b05221054046860509162aa42d58619180a08fc9d88f830b92396415a87cb0a0a34b2554ccdf0916327c69885950b76145469a8e5925de2aa49d84d35891605ac6968095079a1d7c37b8fe323ed34c666f91b5047e0cec28a8d2d25c23962696c33102d6039c04a87570eb63cec84990e9021a0ad425787ce9a4f02ac2208e1a9a27344c1598d25a1ea3552689c0ab056611047594d0f876e0aa2655c28f27d1328e37b905a82a30e5c1d3814b02a21c9c0c88d4a989b15dc92c4c038252043a140c28105960c5238dc05325451976362865c829306440a540ab908e05240558e00852b02340d3d50d26ed02ae65181490fce02ac2438e208157328c99c81a7234602ac0a48291052a328c01d808d083a10bc21685950c4212bc11f8499065220343ac87cd012a14140b1816b189a32ac15a830b0e364a7c6018e309957545c3e78df0989b0a4401d842f0b2a08fc19491a302921f9c6268c031c5d328e14881490076311462393d918061fd43b0809502d650446f74c038b12062c107803b085e10b42ca84af047e416c1db82a908ce1864a784295852205240d380d70076023420e8d2b1a621f9c6978605090e4afc24c8d2d101a062c3ac87ed0f9a0254217850502d6165469291b525c1052605581a7108e035c01d8149052a1d3c2448c0297f34cec405880f1e761d4c979474f908e3aca14ac8470076023420e8d5709124cec40687590fda0254217842d02c6188425787cd0a0a14a46ac85890a9e4bbc0b58d34829302ac0d3829521f2122414880d70076023420e933b101a1d643f68095085e10b40b185950c4212bc8da823f0f9a14142948149061605ac1078f832a2e0a8c233874f1a79052620a85050652058c18b929f056a2fec0c8814902b634f45fc82cb059a4a9a14ac291034e02ac06b82eb082a0a5465183170cd632ac2458f029957211c01d841d2346083c7c195170546119c23986190c360cac6558d0f0b12062c8d5854f0e2612bc25c88730d1e05ac6364d0f9a0a3404731887528dd32ae6878d1519e230042c4926299470a5415a8c4b09161f9c7814c4b8076382214ad4711a4e305c60d858903160a547c1846708e61864554d4f10972495a14ac7e71afa122c107948f1836305c20a803b011a107415a82cb155208040c880b10eca1d643f687cd012a0a54282816b06d2068c69d4c03882a4ca4335933b29322034409880b101e1fb441b8f3b0ea610bc9798621236e32aa600c7510eca4bca3e7c20f1f060a8c233874f876e1552055c847015638040559335095e00ec3a78e231fd2025c3ac880d2512127481385770e721bdc20a905b170619ac717474f815600ec04b875f1fc64cd4257951b290a1d3c71240ab8076211c05595151d6502ae0d3803b0e86165406b8291047e1f3c6009515108e0bac01d8d130cd602aa600cd7f1fd21f9c6c447cf85221d0c2ca823f266a12bc01d8097108e0baca8a87cf015619ac78d86f70dfe416ca098d051a0221d2055c03b226e04a420a80970eae3cec99a84af062e0ad4055819117f2521477f4bf98b123fca3e7c03b2a2a025c3af8fe3266a12bc62794710e9f16247fe954c834f312c15987cf0076023420e8ca321ea10540d3874f264635746ac857717f24ceca6e8d5b101a202c99087590a5202523a7c1a70566468c75e41a7a1ea1054159803b0b12062c806941f040604a40c8874f2646300c600933b17f6203415a8759062a0254790816b034e34d23a7cd5717f2014c0368ec10e9e122c8b54ca38f9e312c87a8ca32a3219ac148803b011a107420a8315056a3b24244932326762fec40681910eb21fb404a842f085a058c2ca8621236a1f3428281490a52056c69e4ec9856a00ec68a848b1a4e38267ee90e90eca1d643f68095020210b2693d1a31af134568d18f149947546433582910076162420a818b201a0c5410182b503220fc45fd8aa9193f0ca419583c297f7122499d929701612aa615a81291552122c7ee8bfa955334445544c5588ba14ca628c03b1fd2211c7644c4b98961f3c175803b2a2a314464f90f5194531463e78c4b21ea19ac01d9515082a31442c492711a293146a4288471d79312e14882170f9e0bac01d95190cd6545487a8d131896105418a82b500765454a098605189e014c78d8a370e5a4faa627d4851af1312e87a803b2a2a0a442c484150316403418a820302520fc489b8c1717f7306c554c2cb254d1f3e01d808d083a43d43e78aa90566349c701841517f23824302848726ee20343ac87ed0f9a446421685050a52058c702858922124bbc0b58de697f319aca504aa98f9e00ec5548e030b3e548c714866b05a24bfa554c7cf007638042cf951d21c11f3e01d82912a3219ac3e78c45188e38aca8d820f082a523c18a82cb254e2aa42ca842f0fe63f8c31286ff2a563892554c415062a31549ec82cb082a1624a1547cf852243d46278415062a0ad4625871b17f22fec16582cd257e4a9ca958d2c8e37121c302803b011a10749bb8aa9101a204c407871b0eb21fb43e688370ea64464217842d036a14a4250816b02021f3c038884f2785312e6258c4d05960b348d192a72a5638ba627c291189e314420a820f062a) (q (ReplayFast.packedGroup 6 0x62c84451c9819a387a844c3a526c2057c3868713004a03c484482a8a35718dc38891c8a2df11cc2aa500d8076025c3ad87ef201a10ba8b5c03b2a29092e125858d0f59458610982aaa293058ca1d50f98b2a527a870c195276d08ce01d8232a19b0b34a4542338cda293411985950aea10bc7ec9372a0db536c2174d87a6e615f46c3504ba566147c7de4fbf8fd61fd479d87551f7d40362ca8a4c9ffb47c42449373015a04a42ba92649fe71c5423e863c9f7f4cac93b90e89e8719b478dc611285d382675f8d7b044a0e0a628cf3b21d12936336923c8e871c549d746218b2a32aa169c2d31c1103360a48621019a1d0c0a48621019a2932310cc5102921884a358caa9d93102c8764df78d8e1b0c2ff4c519bee1d0e4238eb30c4200ec04b8759101a1d0c2ca8149053a54dc628866b21ae216c94f802100360cb4109840b290537de31080ab0076211c6fb95151ce531463108c509c770ca4196823c9a83123c0dd80bc819b0a3c7a180cd1956179c6a04621829218846f8c48f245130f6166840b062918866f88c3d029218846554c3d9be230f40a480ab00761f9c6558595085e47bc3f58f3b1d923a648d1816b09163a5471d95171c624062764c03b029232ac2ca842f1c6f1fbc407933a9c63064415a80b0987b05240558cab234616546fe8c3d23dd382616b83689be337c47048e3105663aca718c1711bc938261598e009be30acc0558e731bee468c6f28e7502c605ac71b851720320e940c8815f004a0a8c15a8bfa9bcb00ec6c4c0951abb1d64a3e4d41859e0c62699c185282d330e790831899230e949de82a308e64f9263ac3292a8d30fe1348382987b083ca478c3d187e058c0b58de52a2e0e9428b82cb02be0064076940306d11f3e168904a8e9f435c0108f2c852b05c404d4149829235bc4238149052a0a44759429582920a54294874e8c431654a5e4529807605c48f780950b2a1d6c11f87532126330a14ace31029318840a482950f9e211c294803b012e1d6440695370fce35723e7c5290076025c3ac880d2a6e3fa46c4429582920a543f380ab108e350214ac14901560a5431045298a5241041598d548a5314a4a7093ec8a530acc0558d410fce0a566a78487015600ec42384991a8220343ac82cf2a2e02540b58d32829f018ca7e41498c42053c14a82cf2a8641047c1820f08da0a8ca8b83971cbe3fac0b891e901ce1d5c0288f370292030a14ac291059e0a54055923e852b02ac01d841d052a4ddc282880d0eb21fb488c842f085a058c2ca84af0a5208fc3e78e8c829f188416788470c422934aa18eb9108e185c86b949d054e008472083971e5a059c0c891190eae1d6479b880d029e115424c4a4d908e02ac73846219d92382404980ab01b200ec3108df12a2a211c05582eb007631d41488319062a4cec40687ed085e16542cd8623047e0ef45268a61146617bc1268fad150931d66a08bf9a3da4cea310c03b1be254546f88489108e382404980ab01b200ec5fc8291063219ac99d9499101a204c405880f18e61fb441b8f3b0ea610bc9798621236e32425fcc8470156014c8f48bf898e71224406880b101e1d6479d87532232445c0e291f097f312246398c7517f137c67048093015603640558df105220c546fc820f054652f42ca83af047d38267048ec99ade386c9c78e3181563a2a704c0ab1c1234a499d880d0eb23fac6a34e09856a4c9c704954305a23882704d327015637e26f8c8471c01360e23682aa9a97352c782441786560cb415542d5819e533c16a85870362424494d8063091e105a6adc37d2711105e953918d082e4ad26acc1b5106e204c9bb40ab81561f2e06782cf299d117e0678415059e0c5213dd1271f7e44c2117c6052061054637f9080815705443f3827b02a202ac836845f00761f2c3af87a91ab209a4117820921ad35660a8866b082a216e16883168f97117c9ad427b9d6602ae055844108be00ec87a80970ebe1d6c7f187ef1aee35542cf926b0c5a12bc37b86ff20b635c20a8c27b1e061f2c87a827b0076117c3028d7f206235e442d80ab02a2452469547cb8f96216a13dc0ab088209ec87a8d7484f7117c01d916f10b6165465580ab090e110422f803b012e1d7c3ac8837101a126c6ac8fe304f642026acc0ab1a9711046bb4b478016043213dc2910c0a085c17587390e5619148758255278221543d9827b082a2d1a69ac19120cd349e3f88775021d3496866875e90b7349c22f803b011a107487a8d251aae35f4695859f0c0a122c313885710b6217c3e487ef0ec249ac04d84af02c614a46bc8589257a058c977816b1a75349669390f508be00ec04b875f0eb61d647f187ef101a34942cf926b23f612bc6978d89091218b424d86f70dfe15d4aa68d829a63171c2fe4d278156117c220803b012e1d7c7f18eb30b3e47ec7814d13a84a1d7a554c0211a25117e15980ab1552117a689c01b01052aa63f38d2508821f9c759445f9552344c01d808d083a43d46938d2b1afa51c46bf848b02a235e425986ff02ee504469d850b08be34b67b0853882a3306c60b8d7d091650440a88d3a9a4f43d45548d13007634a4a708d771a4e50246b84d27a9c2303c6098151282234e20a8c5890316083ca47841502d6039c04a87571e763cdc0a882b5059602c4953926482a3083c7c182a308da) (ReplayFast.packedGroup 6 0xe6a994cfed01d14c9e0739168a647145c1a450958b66425297fc1671cb547b61598d1325853dbe0b49506801300240079320991f1104066414d895e10ea0a4c6051be205240a68487191e34847f5908f0ebe1d646b88fe3101a4ddc21f9206991f05340a492ff090e4c9c6e68c8f02e65004406904d1ede366c28593229edf05cc2439401101a3f54826844b1ba61bfc7b7853b0b2a12bc21d801b23d94c9e24792ff025a30b461884870846181432084770a2212fca4992d90dee1b9c6e9923d1b0e4d8c406880f1b6a3f543a992070c52189421f822500e14c8e8578dd2a5ff121c3028feb211e1d7c3ac8fe3101a12646c3843f1e16481e23b84bf2926481c9b652f397f615323c1c78322d905366f88d6f029a372a814c6b50d1d05360a4844b1fd61d6c849875f1fc605c4018812d0c0a40a477f8f051ede40c42ca82b3029a3aca814d3b3180216549d38eb2829340a40a484871be234847f58759101a52fa0a4d029090e05246e18feb194f1d644068d871ddd05262438df1088200d40a48c23093236d440687790fda37342178595194e05941258d9a994f121c24c880f0ea620340398ca6a5df05cc6e350298c0a40a46e58ee71d6605c4977424b859e092a977c59f056621ba814cdf11ade372c3208ee71fd60b3c1078f830eae1d6ca8b948f054611b4239861b1e6e424c72c83970e4e46746018eff032240a295fc02f1fd14af681e880aa5770acc7f4525384d2494a95ac46b0aa94a8e2939080a4eb112c938c4af221d49962b784d30ae548fe0dd80c2a47b11b42c184cf25753236646875a829b0a44026843b095e0534087522990225002600c5bd2765087623e8c0081f3087407c52078b2a4eb28fac02f251144ce21a843b08ce44ca8f6c2cf29fd47261e98f9ea35718448dd5149803212b2884c48f246542ae15184670c36006c8ae508f8af24f22843d493095a2fea806c75f1fc647ec7fec59527653f7623c85b50cda3efc25d91aa9f7f11e422592069f7716d45264fb9832247d27c7c19129953dee2858169215d3dbe37f91f68497145c0c2824a9c7f1e148a54e3ba3963fca14ac03705293826023844d1f7137968428dd09b13108c02390069b0f15f424d4d819272089c4a34d3f90b247ea69ec29d1f1d34c624792749847421c7af4c21984630841b44d15859e46b264fc0451c75323e6d385791b9932363f78430843f00ec3ac87ed012a10bc2168163043d313e0c78a02983f3e5c1e24c0381ce52e2600c71521552fee386941497f31b0c36386790d0634c25a8c22710911d4697a80968e8b14740af40818eea0a3c851823f01020cc4601458d832a3eec9db4383a2e21fc47b087750966423c07391e503224f840844233885e10b410fc595095e4eba00ac015043e1d14119858d0706468c8b58efe8707468c77f8bf922f2122401d86110706165421791ef0fd6058c71e8f3b294a38c49de4383a34639d414e866d0c6e527c22886010dae3dbc1c191ef045208945a847458b1a1c6e8d18e1c8b1b3d0c10f4233a1ea005210cc0f102bd03ee12e826106d103d61d283c2802b005410f866d0076025c3ad87ef085e165410c80f5247a313a07ac0f50076005404b875b0fde10bc99a80cd083a0bac07d4219802a45ac07ac015043e403407a40fb8d42025c3ad87530b1a1d5a07ad4851c39005600a821f0e363d0c33691a305d603346bc80fb02d6398c0b18d0500b200ec30892ef293a18e468a8595091603d421740fb807610743a24015843e1c6c049801501b203ec00a866d04661224066803b083a0bac7df842f085a165410c949f0707058c9778e3c802b105400a80fb8cda08cc8d1803b1b1218440b1816b1a7a4ef4a5282b503222fea00ac66d0076107404680530706058c64f842d020203ec8f893570ea20ad400a8209235921ce33682910b6e53b464c474b83523dea38dd1a31e863872119d23d229208ca1c1c489070644641348757062e3ceca39421f819a3c048e4821f019a468c38d8bf91d391c6e8e4821f007636248e48489019a058c0b8816b1c7e1d2c38d87ea8e97145c3a5875710164dcc2ba92ef22111d2e244871b9e76145c80c8e3104970e949f3421fa1ea033410f91c9049635347f58759101a361c6bd424b843e472406682eb0e96014c066803b083a0bac8f48e970e8a122402991e923463a746478c8d007603d40b5842d1c7e040469f871a843f087c8e480cd0076107404682eb012e4cd43ab875b0ea61fbc21786a122d6092c6bd474b8076025c99a875b0fde10bc35087530eae10742c6c08d049744dc029932b06f603e410e824a843f47240668c1f0b1a087c8d18f12843f033401d841d05d61d140668415043d16368d18d80843f058c244803b083a02340298c9f085e10b4350810101f647c47ee8751002a163410f82510e951d168f78873043302543ad87530eae1a840468053070647c407c82251ff903d6029803b083a02343fa87ed0eaa30048f8932b043203d43a24c1f819a00ec20e808d05d6307c8f78873012a1a843ab875b0ea637946bd8e0900a60e0c8f880f9042e3ff6098824a9a7f064480c4c9f80a61fac3fa87ef1e761d544078ffc983f062c20a8c9f019a307c685816b2112399260fc18b082a327c066803b2676203440787ed0ea610b40b5810123e2307c69f90898a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x157e1ee855ea8e306cca5d50cf891a433aa35c617293941a624794e6990f060c643478782da41a22a0c0910f0d088601e8220843700f410d453d8a8214f2108d5330421495e2399256a8931bb423a543184e600bca0c8f330eb60034a18544189be15ca07cc5bd1fbd01be07c806ea87711942b5539b82de122c0ca91210eae4aac000800322d14c769cd875f0eb212bc7f1880d263950ae17181bb20fd42fe244908ea007016c81b80cb2005173622690be8b1f1ccc32586490b1e1732a12c0c51ed9505e0948fc0a82b1144a535413889e40e22c6c80d0b1a202a84ac03304e601ba2d3c5a721294cb606480e8a00309cc99646158c2a4572661c44106371224a3a4061a002018416c866b0636330aa08cc8f01d1500e22091a2a7db3f8ca20538382ea4ab43ae879b27054c6630293188b6316c48c0422f856608ba930c48b24c145460239150870700fc1c153eb856255429f4c42b14754f9e1d882a8a7cb195c9f0c3f30e4d4f6600c801f01094ede010801b01094ebe2598a0e9d8b0ab41588ec4a5fb4bf4775539187d60aa2991cbf51ef14c367bc930d17eb1cc45fa530d8e522f225fac73717e9323601d8c8d01354bf615982b11d4145fe01d917f086136ee7758dbb055e36ca8d2c037234a3f0ca374fa382e23e8c7f552f7a10a03a28e2c4af23894b2e07480daa55f3f5c30192068b1b1e1479d858ca527016c6a0522980761074046850b0f921d5c25448758eae3cec8c38874a43b06ec2b751558562508c3af875d1fc63d848a7845d243943160b79118a0ff016ca65505582224f149c85043866a4adc13e45cb8d7e162c2e5411d8236047405e4ff98c1a164a7f3cf3b22a93f5e211847722b521ae05f83f10179157e371839a8ab3157c2ac8474895305bc04a41218af621aa079c4a9024203ca6c4c183199d33ae01c951486930cb430e81830d161a041958329082a0d240c587170789335624490e899a70a442db823e9937061c9dc4c7f88824ddc94b918682ff05fc9914b319be203a21a4c32b06520d22481c44b217d0d2620a83c2868f0ba420b432da14a33aa0c1d0a519d63f5c0c182eb214a3624074832d06520ac4598834726c2325402283490ebe3f8c14b82430b2a47ec7e58cd2869336241a38b3103060bac85280e926c23254a77846f18f23f5c1588099261a058c1a48c5e868f060c7eb82b1068e3fe4406434783060bac7eb82b1214a36240748347093a12643dd8575208631fc6078fe7206a338c37b8511097e15321a3c43f1206060c17580e116623f5c1588d890656410c63f8c9b217643642de8c6319c615c40b385790a160d1a598c18319aa085c7eb94190ebe3fd41588c7f16620bfc1ff8cfaa087060c17590a51b1203a46644cd59b123f2c7eb818305d642946c480e926c231e4a0c8759101a334c2438d8719a9309e1968329055e309c02685bd04893f5e4818c2c9f970cb419591289b13060c1758b3499e712446798f2c9a8741fc0ec4cf3a086030264fcf290bfd31c623c85b50c6931be2bc803f252612cc22a92f698af16dc8624903a14a240c664818305d603a459a4b3988824b2a481c18305d61a34481805b166b0d641ab832d06560a8c154861705d12cc660782731935240e346832d06563db415180b301bd060e65a8cf318fe42940c1468d8846012c80341839882060c3468c6f193e33ac1598c9a8d1b060c62b8167013231bc24481950eae3cec056805106ae0d6c0a281c11206011c481868d00f2288a346c68d0d02240c02285c706522ce459a8b31044e326a481c903200d31be62b81950306059ca248c0e98af318c62b818325fa058c7f58759101a303c24494490322350ca0092ae98af060c637875718ae4bf40b180950072327c64d4c5798e24b0c64f8c569a870cac1978d4298df31bc631818525f931be79d848906560cbc6378183000212246718bfd82ea3f5c04a43a3901a50020c1c68d0d0248a4616818317fa034c0218c9f1f9601446c4900719d6326c2e383a319913f2e79d848906560cbc637c0ad03223f2c6314bfd830612245fe8c6f00a6303a637cf3b065a0cac19780ad015e064415a905502c12ff691481831e761224196832b17fa014c05782b50545060e0c18c2d2452122440593af25fa500463753afa75a06046374183985a48a40c18c62a71311fc92f5229a712065424480e719c64edc3c49228a75b1224a00538f8912065488b8f3b101650029c4cc2d065a0cac1949305031a0f0c18382a2a6e7202c9df52fd8a3a0d22957c32b065e3f2c63750a5865a0cac97e4fbb8882005264fc28f193d33ce63f8cb527124e3c2118fbb087e4dcc616848f19e6338c23b85112766436425f949308ea16542da8c9b0dee180c7f592af19d533ce616802f0af205d4956875b0eba424c3cd8f61275a33ac0a48cf305b2429490e8cfaa14b0cac282850b214a318a9d6c32b065e3efc257812d1e82042429a819101ce14140b08c62a55f0acc79a862a9f774dcc6168feb02e204b48f4875d00a21e6c7dd8cf305b23cb40c881d50afa33ea7ddcc2d090e05249578ceb1f76338a9c7d389196a33249c78c2ca74f1104607538f9be24e9c9c78ceaa74f323c607538f865a34529c4d08519694dce6f88c0ea6db0b64248860b0cd2197a0c1c183264542ee28e90baa6c3016c6c453578682) (ReplayFast.packedGroup 6 0x188c53e8a6514a246d639a86930dbe5184448888b10fa1f4c9ab93689d3b531c02781711d39289e1dd83af144e188c83380931cd5289e53e8a51144e1cd434986df073a4cdca304e0f812601f4a63804f07760ebc1de83850d861aac70784f52a6a298c0a1833d082a0794206857118ea0a148da81592a6e55a49b58e6b05623b52735d45f1cd555a677c82b11d9d54de51c8a41146a280c51d8a230856051c72955359c1e0e14771c1f70285383e355807d070a0cf40228d6500f640426b2c6ab1a35357e149956e9a370e14ab8833c80fb13dc03e845119531054ab4407d870a54dc03e4b8986ba106203ec4e109e601f4a91953503ca15b241dcd1b056230da03ec38506ba01f420c433b948e2914ab9869b112221f4366407d870a0eec02794c709e6138403e83bd14c607945c481c310760ebc19d846d21510cee1c283bb009e531c27984e100fa0ef4531835d03ca2e240e183650ada15ac37785190e4e0ca441d833b195120ee19e8ec50d22291c5228a3f0e6a20ea5c4c0a308c250ea5aecbb50a5a2eb203ecb5d077a531c02783bb070a01f45b2c067028501f603e84f301d211446b280df14c501f6279844b1abe3b3c03e8a6296bb13cc21f94c7009e0eec1de812903ee04f45318d651dba00c42258ecf01d24b247074b5b9dc60acc8088ea695ab2b545ad9575172d2d6e298852f17112afe5ae8b5b0a5e14ac55f4b5d96ba2d942968ac89d8b3b146ee82af1b712d6e5ad8ac0aaeb14b45c65573948e28d4522869328c155b6237802a9e5f3cbc3004a6194d229fc2158a60a98f531c0fd84f309ea0ebc1de83bb09d245bca86956d2ae617f2ab6c385053a55b212ec3e504b955ce13182a6aadb10641f282a6aa1b531c0fd95689e5f3cbc2fb54c787760ef42a88bff07760ef41d782830aa6119c854428388e642a2106c283041929ee0218fec809f0ef402795232ada531c53d47038e0628941ed8a4e94f718dc1c2866d08320f9ca694703944a29e453b8a4f14f6051c34987290e05531e1de804f2a465354a63950d07ce5102ab8c2972adf428c79f556d83f60794a69556baaca5572ab4c385028554361c283bd0c6e19b4aa6404f877a013c31b83af061208d2027c35d070a013c0fb841894c7298ca86556782da05ac6f05565aabe55840a3956394261cd450e556194aa1cd4527555f944a1cd4515555d9436294c0a38a28aab7284c39a8a1aaab305cc6d2554f88c611c431e425788f210f2027c3bd0c6e0d7412b804f041a199c1c2841903ca0ef4aa6833d0cf61c9ca69d4c72a7e534c2b7404f875e475c02751db82ee4ba48ed810e809f0e141ae841907764ee45ff813d1f7e013a12bc25904ae0ebc15154b1888252c2aa6c1fb08310ce636d83e106710e761ed839caa93224443e86cea8970f84a25483b8d9a20ec2bf554790fa4b32aa2ca0f0d2e286a05dc05b0175550e2af888b28c12c2e5858735161d550634a86a1161d489e56d8ad315ba2b3c56c8ab70d3a1ca42af887928b53eae34b869d1655225644a92269ab73eac13ec37d049a09f2591c37d08112c4e1768d5a96130df49b44b0596262c242158b22959b2b345828b0f163e2cac5738ad90856188c1768ed0959b1b341be888110f61ec440b827d049a2b8456f8ae928b22b3295ac02505552f8623092b497ab2f54296852f17b12f565ea853117c14cb699680deaa0f01ec2fe4a6382c6298ca834b5b96b614c45b2553f88c211942b7553b87ca098463a552b83ca54aaa9ccb270e522ca26cace19002a3652a9bc1f700fa050aa9ac38508a2050a6adc24d1ab545be233916eaa570f9ca8f55238d8a0fa463a4bef8e5e1cd45f7427786fa54e413b426387ca1b1c1318c74aa3f1d140e0551d9fbe050a5b3c72916cd2f7e5f68beb0e562f7aa8dc5310a5e26d2a8cc06327bd44de017913694c714c42978a62aa1b541c509852b141d541e50e8a690a5a29e2a7fc37d103d2b5656a8adb0a562b4a9fcc7d51f210e3e1c7939700f64fe2938c43f24e153f68ae861b0c29446e09e911aa4cf04f4933542788a2509a639c02f18e5509e8658f8aa7a34f444065317811e3cec3e480ad0a0a4c5a8e6c035239a40aa84dd2ad02ea426a9d6c01b21ad43562448195015a3cec40593ac90d7010c06280a0823b124402d90d501060214435811d284d530616890a6991b167c64653f389664c4a87bc25905d13d6e35b8244881f12447ad438382da0e0a14cc13d27e60a64143840f036606b4a608155111d103e9f9813d01ae424410290f7081e020c67a888ea563119c95842358c220a9a116c03300d5001611a8005045953b633d86870b8d539e1ae834f05414846211926f2421536e305848d2375532e30b8fd6a6e74c849b9455f8fa6157aa5fc5792626115484754bd809603f423d848d0c2952ee69f93bea97341ec7eb54a1901a4dda8e7c13d239d52762cf91ec991b0acc64652f9a23a4be48f2547d8982524a986c02502c149b691b90c70dae4c927c5c089010a017c91b4615884649b48ae40fd88ce1852008c01101f93de61738f2c894b129c252815e8e071b7c38193371f9d102612682ed1f1510161ed8f90868310241a0840497eb4c347bc8bf5179551d69fb80e0a61b1c64986546f806e51ba0a7c285029d1d3e171874ea8e70b74a8f4fa789163e9a9b7c58526dd)) (q (ReplayFast.packedGroup 6 0x9243ef87a10b460df42c58a3104b629ca31fca151406287450d8a130c461cd45288de2894b01f40eb86b709da346a106c04504190a1e1dd807d17fe075c8a394c7009e0ebc1c283290c7e0a1c2528ca9107629fa252c2870c7e0eec03e8bff03ae451c35b94c7009e0ebc1de8385008a01340a184c709d2079425288170ca20ac477295651c99205e1dd83bd14362a145138a768ca339acab18f1c850f075c143463f877601f45ff81d7228e531c6e64287948a29041de8a4700fa0ebc274863e84bb1cd451f41d780fa2ffc1c281f7272e050c03b901082b3119423083e707d215ca03ec15900fa531c1dd838504ba075c32881432a3a14b440b8dc7111e206c51c83bb04ba0e1432881430a5a531c0ac88172a3a371c6d5807d1aca019c1d783bd16162c7c5908b1d1bc21ca458295231f360a1c1848ac2903728e41dd825d070a19440a1852d298e056440b8c3700fa013c19483e7103637046af8ec494731944a6383bb04ba0e140a18159102e54740eb807d148214b46e3888f8b3e55c46dc481784ba0eec1de8817111d206e1dd83af070a206c6f880192a55205e03e83850ca209740a183bb0a5a54740eb8159077a205c53095591439205e31186ff1b6205cc50a479982e6365a328c25d07760ef40fd8a63081a079420a81fb04ba0564a63804f07760ebc1c283290ca21e646e08c371d8a4174854935508da11cc30d87270add19460f2825d02b201f4a6383bb075e194440b8dc7087610d400c8465146a280c511815f028e367a40bca3927d22902328cf77102d075e12e8159298e013c0eb81fb0ca1205e04e80a3003211940af95368ca30eec1d783bd0ca21e6604e8a65014519465318ddc83af09740ac807d298e013c1dd83af077a0fdc1c281290662050ca8e8d650a5a36b46ee8dc9102e00fc2598173161a043c57890930aea1e6441781d723ca06448338da08a5b010c04e425d870a07dc9cb814300ee01d41dd804f298e0564a8e852d0ca2097440bcdad1bba3724259817315a519461c281f7028601dc9cb86510a5a0e140fb814300ea01dca8e939702b2531c02783bb075e0ef41fb8129066209746d68ddd1b9212cc01f8173161a043c57890930aea1e640ee425d877602942338463075e404415382a9067a009433c825c8ceb12cc569452d870a07dc0a18077272e14b4328c6ab20220cf2296c38503ee050c03b80672a3a4e5c0ac807d298e013c1dd83af077a17f4300826306263e6c3288a5f159a19d45ea8abf0c460894296869516262d72296cbe90a5a2f7233ac675161e205c5ef8bd717862fb434e9542902f1a4c40b8b5f16a62fbc366944328c1205e349837d0da221ec40b8ad5175e2ea45f79460961f2f645f58b6917721a5c56a46758c4619d45e98b7117762f74176842b1d9d19d634a867521722d5c5ba86cd15c3157c43c46758d2a08941be8b130da22eb45d5842b0ce92b3656195410c462c645958b2f15921cbc1128acc95872b0c58f8b2115c21a4c56ac24d05da3eb252fc3bb075e0ef456a8f9b08320f9c52f8dab244e2c2e0b290671b3d297e20c83e71f3654fc0524651862607dc7cd80772a9a19bc1f3907f0ca20374a20846501490cee34e85310dbe0df4394944482b301f4a63804f07760ebc1de83851c1e05640fb833b272e5474300831314bd29f60bb81711d09297e7cd922702ee024c0b88e85147b038459880dc867728f403e8e0f02b207dc027838502520cc49cb81432a3a01dc19d937b202200dc53e82ad14be3b4253ec03714be3aba19dc1f7070a050c03b939702520cc415882b30676404401b8ea114bf12cc8ed4a51806e476a19dc329067528f603e8e0f02b207dca63804f070a4e5c0a18077012618041898b5b20223b1219dc40b06263cba0acc38502b207ec0a183bd07760cec447815903f615d403e804f07ee04a49e3803702ee287450a936b012a188c3ae90991d0d223e5238a030a6228ea05dc3e707ca02ea40dc3290816294419e8679111e3e2a19dc15903f6383c03e94c707760ebc1de83850676206c50a8e9d05620acc0a181711cfa32ac73a481b870a0ef41d7807d1c1e056419d94c7009e206c52f8a67150a10ac3118a7c90371a541c283bd075e01f470781590676024ca63804f10360ac4159862314c229a45408a3d0cea0c3c368837d146528f652d85711d9d206e03e815903f60ebca63804f077629f474e936a867707ec5228a391482291c51d869508560cec3948a491486137c7cd8a3d061e127c51684b706fa206ca0341599c1e0eec1d783bd02b22b545228a41148e18fe51f87350c7e55ca0acc3bb077a298c0ac4af196222bc45878b0b28b218fea21863e94ff42a482e8a7f202132a66628b5b2152417453fc61707ca096485982e894b73b147534a51851e55ba0acc07d298e013c1d78a5b14fa0acc0ac843b2ad23ab46558ca882b30ebc02794c700fa296c53e82b30562294470783bb077a0e1400c815914fe394caae95651df529fe2b8951d082a3a9a53ecef9087610d4532c01b27e1294652d8e0f298e013c1d783bd070a07941f38a512a3a3be2528c2b314a2188c5428a6915021a5433a93cb06fa10641878a328ceb220443d88291036169433a84b694a329c453e8a6514a246d453f4a5b9c1e01f4a63804f07760ebc1de8a5b26d6298451381e51d3a) (q (ReplayFast.packedGroup 6 0x22622dfc4870c0a46dc79d82bf1f4e3d4417d941d0db60f5ca1c88988aa3162c42788070b490a0e141832d0c3a19ba252c8c508131cc4460439996624d8466742c5830e3dda141c66b1f962cd20e4c75f02b23f8c25781c90c59098e220803500a6122424c92c725924a44405824d06f63cec20480ad0f5609761ef81111f3d08ee2df92108287110496440bb80a64d7a027c38501763b8c0274077888210ba027c0bb070a013c0a1407588ce186c8ae404f809e0e1403a95131f2d01d60f282c500ee01d402783851f2e098c26c823907760ebc1de823b050655ac1de83af0776105411c823b05060974531839927ea367a1ccca6307324fd47264399856212945428a55146629a451583db07320df434b947b0da1129625295610e6a1a4c36f839f107628c2252ca5314ce1b7c1cf869d266e1c1a12eca4704ba2912141ca632ace4fd4736423b8476556c50e4263809e0e147cb8217047207940e182c500ee01d41dd83af077a0a0c50e8a1b1412280450889ff14061a4c35d837d0646045c1ed86d1162621e45028f9f04c6093c50b42838506293c5298a552ac214bcab390671cd90a0e1418a25144228a4515955f06fa14bc2524283828e0f6c3288a6f0dbe0a0a162c0bb2a190a0e0a3839d0fae21f41418a7714f228c41be86930da10a0e1ed8651145e29b4537837d0e6a1b4a05dc13d017508ee5318a0f14022874aa28a1b14125184a218b0881771b3405d415980763f2421840bb85060ebc3cc838507760a0c8a380bb009e08ec3c88077075e0ef419481590e8a09de00f80ea82b3168c2a884ed010a3e2c02f8159058902ee1c28283009e08ec3c8807707760ebc13b84d909da1b3405d808527b254ac02f95230ad91e661f2905c8d9b0e1436682828f1f109421184630aa6131a366c3af0d9909de1c28283075e1b3413b4237847608dc35a832924464fbcab6855e84ef0a0c027823b0f2201dc03a832904ee0f9422884f90d923e2a13bc283042e1e44033807700ea0eec1de8276817737c405d841884ef28145008a1d2a8a286c5098a0305da093439a82768abf1bd482f4283870a3e5c0274077809e08e403b415982d605c462940778abe0e141d7804f1f2e0a0c1c283bb03f6137c0278f970476050c0ac80770b460ebc279815f27b21b363ef905c8abf0ebc1dd8385009e3e5c27483bd22de42a21e7c66d0b8d0cee2db866e858b30840b28c2482b314b406980a502b2106203bc077058a0eec03a838503f61f7c50d42c587760e140fd80770dc62b141de83bb03f60e1403b86e3164e0ef41dd807503f613a41c283e508321b8c1d782c50596548a162c2c52a72516c579887b16520f749fc4077877601dc55c83bd07762ba41d78adf0dbe01d4573869303f60e1440d88790fa60cec1758419079e0e6a19dc1fb077601d457383bd15d21a4c1c28799077a0eec5748249049e548c5718aeb0d8e1ca463a840b1db501de19d84e900ea0eec1d783bd070a01da162cfab0d262c4203bc07714022874aa28a1b102e282203bc1fb0abe10641e783e900ee0bb45638ac915762b2c44586cc80ef1e3c76d888b16562bd456383d9049a1f643db82c5058e029c32080df01ba19bc03b8fec9117222c56487291595222e4458af716222cbc7d58ae11035222e349872915f2205e40d947b07b11e3e5928ac52a720bb476d455f8626157a339c8791035157e5928b27158a1e3c40d88790fa60f64579433b80ea0eec1d783bd070a0cec501910103f62adc5678adb15b210641f48add0e52157c33947df87ca0c1c20c46e387ca0c2420c433b89d201d41d783bd070a0cec5cf8b4d17462e345bf8a470d2e07ec18984191f360f9c5d38b3f0dc6223a19dc075102e0cec5ce87df09be2e423efc075070a0ebc5be86df03f6222c1f387df0831222e59e839d0fae208441f47df8626291219dc81703f60ebc1c2833b16f62d143ef8b811f360c4c51a47df8e521b6c3ef433b902e0e1436f833b169622445a78729259e2254445489183f63e6c1898a2c86771b7c34e833b111f0e7441dc7d710fa206e1be86d086770e1441d833b103520ee0fd838507d2158420c8b3b0626288a40dc1fb17422d041f38419062629223efc7df259d205e2748075075e2d245c58b7906fa1b7c40d8b8f0e52205c41d816d25a120eeaa387d6903713a41d78b79064601d45c586bb2a46137c2b08249170e2cdc1ed839d022e53e240bc4e9075e2de403a8b8b0d2651843efd54711211e665b28fac8f2308e4027478f8d2e1a4c5ed46cd8abe21e434986cc8ce721e496644a58d265524a3042879d1a4bfc6e64075870a0a1c0278f97047213dc27a84e30286129403a86731f3610641f3856c8e0700fc89884b31a4d19ce361840b060e31d42ec8f7e8c7f29f49778da48b4738f43cc8d9f02ca36aa252c23b04721b0c1d780852a764172143c4e309ea013c1c28f97075e079432a90a883af1bbc7aa407d9b3205b46e3404f80fa13bc03e8bff070a013c20a840b0286083414784ed18ea1b1c2fe404f80fa2ffc10b84af009e0eec1d783bd070a04a40eb9147050e12940a184e909b2070c0f283310c7e168c52a8a2b14de051c1ed8651822e067c3c8878f10421f5426586730739168e2978a71144a28fc5358a4f14ee1a54311814707b61b0408b83230dbe1c0c7e795230fae) (ReplayFast.packedGroup 6 0x2eb60be81a529492eae0d490668e1311f43848fda97534a5c9bb432f865e03c42d74b91a5f644c25c7c51b0b5d13e636184f8971b2afc23c843897174ad40af4705a21e3cac2578595201614e2366c2b10d9a0afc0008704970f0b8430b83a105552e06023844d1f15094e7ea904d0aee1bfc62a914e84a3094c128874096ff0e241878f9a801300248404b7d841e50825bdc9650e6e258a5bcc05d2a792dd628e848f24392dc61f383e501812da608883d51f3d2d7e1bd93ca86030f94180841896bb1a7c1118335256e0bb4a294b5b8a22154a5abc44d20252d4e9a88098967b051c0888b3c969f3e242664b4d8d820d2c41284cc8c9b51243264b4b835e367a0bcc1af02f12d261bf93ca833f051c0cf4b45a19611449924b41a42a030a59fc06916512cf636f819e963f051c58f4b37820623c2597c10502022342592c1af164a3692596c8df165703fc47d4b298d46089c8214b2582ca3662590c1f71e912c7e088819e963b01049734b1ba49a427a58cc479086d2c5e244858d09352c461e9824d06ea4832579c6ff0aee2bca587c50309f61b5491d42f59ae602346768ce904d20a5c75b93eb0442044c02b81330ef63e7c15d82f501612256a3994829073225441c4b0d87720aaa0aac6c902a92c2e3f391a701d12c262bb93ed22c92c16561840e95f300ec9d54af798d247ea57ac1b104011d46244875095e74e8c5714af18f2216ba0d7c16b035e2b7469c4aef97c62f9439b8bc495d712fc82d4ae183f2021a56ecadd02e205ac87a8e3895bb2b2c0b8816b1c722b74aab8ae101d200dc72e813d27561d6c3f787571e761d7c7f182b118c631946f68ae91c823f04107805100ba017ca108f5106d251c472f4ae98b3e49ac31684af19452b86565817102d638e40b1858515c12b9e97a941895c3393c6318c6515c12b8e97a93aa95c311dc023844f20ea10dc2d485b9097a14545fd855295bf199c9624add82e205ac71c9083159504d661e81348f933cec30287c9001e3d420d7c1af02d6396256dc71515b2154c213846b159d2b669a194f109722fea56ac51529e52b3e3088f5d15863fca566d3ab1e7a3d420d7c1af159705ac0bb8e5a94cb43f49d941af82e205ac71c81af02c64e4a433c2ad286106be0b58acb02e205ac71c908302e205ac71c8589035e019c049816b006e05c471c8acd01b6058c4338a6518ba316c7238de9091243c43f68263085d299601b816b056239546f98a55260e0404964486780ce024c56680db012e1d644068a65187237a46f58c3b1be64ddc99a8b391bea12bc4338de70f4e53c2566c0e91c9d06be0b8816b1c7200dc0b182eb10fa2b2c20a8589035e00546f5848900a64b2499d812910164a2c10041af8b121054067941f040606bc167831518ca3c82565c4411c9d2b1e28a84bd20f64b62561c51308d6169a55fd26f29b52aee9f380a495730e041c48242956f29cc31d4a85876a0aa253fca732a9d29f626385bb1eb529de2388463231129ce385871120bd29c610982db235929be24086110c7a478c1dc91d694db031c64d4743831a1d0a535c1811fc11436286911c94d309543218892833f0f6c7e7819f0f271e4c3ed4a67849a0bc413c453382fa529224bc7f10fde3d8440784970a65299624490f0853311342c3829894c70ac48fd885710be3cec3b08f5100024eaa530c27322ad297e9f1822c94ab1224220933894a718442408474949f2bbc0818a8e949301342e294b6948f16f42258570943b427424d4a15854a0a9c10a83a72301100e15884031d1d1e4630d83a72151100e15684030b6e39c2201c2ad1ce20ab4a54861101260bac7c1820f23ae170471e818f080608fc1228045142a0ecc3c88a1c943f287c5968733162d287e398873b1635287604982eb01c228623c8c0931f0e17c40708a07143e282c3c88a1a942b18dc1e683890dc5100e04982b1295217040c791d7074e18447c183eb1c7a0bac1db83af0c6e45e40708a15143a282c34d82f31402199c2f887271436287c1bc8402948b03a406f4a418c22475c24091e30b6e0ee431e45b19e5616c48874a39806a45349954a35869e0ba229fc4910a7d28ce292931890d712044354805857e215c42f8fe3001220143de88131f4e0bec39993be8e074edc0448595047a04a4198870294634a449638499259209b413a880b1e7602b43b8c3df0222439229fc5450a7e152c3b8406189220182517c2b3201a4b0a516c2b3205514f6262853c94571c2c3474a298092027a19cc72b0671047e1f8811e944f1a7c19a4a258a3615a2510c1150265285e35583870679284608c804e940b121c9da49ff831a4ee209dc13b00be0174649413b81060214145813a913312242438d9291231bdc8be488f8b2a44c2404c60509162022446c5a314311ede87a87b691170cac197851d272921f63db8cb5082a0cb430e8680907707c45e448178a22062c86847b78306336a346c7b718664214346847b06b20d6c92f80648fb34924938924a8f6f060c8a28c2c869307ac05e428385060d2466d4799805e403a340c68b0d020cac19483c50786062c38b47918e623e923a2c48f0b0a06c48234707911a40aa370c729133d1b4e689902a8d9b0afc24591588ca311049484009890e181442b8805236e217c3de8f3b057e3e9c7a882fb283a0f5c00494390dc2)))) (q (q (ReplayFast.packedGroup 6 0x324c4cd861d133218c42f08995132e1a542c585a11086201c426887b0d2a1b441a193c0969f328c5a744cd822e1332689c9f30e5a27c25a7cc5b11ce187407b8427123e24cc6108c550e723ca44978927125617942b089291202157434d858b124a168408b8b4f1085331607b8c5d0e6e1cb42b089f2995303dc4ce899b0e521cd44cf85611325239e4738beb194711c4231863b0bd2553a64dc3b30551324e23884630be217b431c48e7884600a400e88e7125e0a0c3188917125209041de891b0452247664b8a7291cf2fbc07b8933125e199c64989310e521cd449a892707d21c9c2b086d90de21574480891d124a045c4738381123649a496948e79f36070c0fa819f11cd324e4978c6988e2118c2f2863c98c724bc1c4899898bb1cdc39c89d298b711c4a3c4c5592661cb449a4c5383fa22fa61ec6c50dca417a513c36d144d30ee238846916fe0e24371866498732dfc0f883ca986f26b44d78729136125565bd8954984330844994c258bda08f24f2c9e513cd308648f8737126127964f28737132d2ffe4c689ad0e6e26ba5f7c0f70cda2fbc8528ab697df11c4231863b0d861b145f58bed93de27ac398899897d70ecc56e4bd993da27ac39b8998962f036445f4b0b93a227b439a89ea95e327bc39889ea94ef27bc39689ec822701a447040f781ee3b6c0898dd308463bbc5788a771e1e352c0664a7781ee29dc76d40f799fe044c6e98cfb01ee0ab41588ebb17da3c3a07bc0f702260bac57880e1114d2bc608980f708e2108c0148dd31d263bbc5858edb15e23aeca0c87571e6e2c5c5988e2305520e5c1d28e61032a300a58bc1131ba603dc74984231dde2c2c76d8af11d7650643ac880d055a33fc67d847108c629cc31e859502b212bc56f8f111e0a2c5c9df4af199fe33ec2128bd915e23c3a5ecc4231dde18740898dd301ee2c2c76d82b1147a229a585c1131ba6108c777803b01ee3a4c67f8cfb005200746f88015087e2c2c14e812902e23fac3ad90930fde2fac75d944d047a1654198843123ba041c2578f0b01ce2f647304beb81ee3a4c0898dd308463bbc53b8f0f02e20acc2cf92191e2219ac4a54a7799f633fc5398a7697d30e241804bdb80520074011802728592f662318427084a2feca484bafa3ca480c0e6916c962f33fc67d846f08c6109c21285750af24bcc7854b0b803a008c907425b84b61752089c1131e0922f61dc82a88eab04144c746cfa45e263a089c4231dde1b3c76d801d117a49e40648e230d9e3b6c45e92450226352c2448d77006a2c2c3f587f50fde3cec3aa880f222e47c40e6937896171b3c76d88bd248a352c2388463240210ba45ec4231dde1b3c76d846316163dcc06988bd0226388c6bb8029003a441409680ba96171b3c76d88bd0226118c2118029003a2f7c0699367014a058c0c08b0b1a96435c6378f1d1d8e308c78f4b0b9ada386477d938f1cad2b762388bae917b118c00e80c901411c2615a92c68d9f03dc74984231dde1c2400e936724f23fb40b186cf1e16388c63780c51a951d1e2bc8b168e13044c1758463003a03a471180a50d9f12240c681811e163984359c58d2801044e74980f7917a1b3c0638bd901ee1acc0898e228d9f03dc6e946b39a9603446e9411381ee374c0898bd91e0a03dc5ed8ebb006a0bd652a842f03471654804929082273c140898edb01ee2f640208bdb04e61942089c0f7117a03546e940f797b222f458580a701ee035c6a5801481ef024c58580a7117a036c09e80f701262c2c05388bd17d2036a07bcb0b0126029c45e80db00ce3b6c5ec801d00463aec15694190ebe1d6c3d487ef17d610fc09e808704d203dc0b181f303be07c408981a30a0617b417a842b000a106e08188da85eb235c483886d131d068e21184250316131a089c2ad08e2118c36a8503095e1acc357926b1e1e18d433393d71e2103de0498b0b014e22f406d801d17d610fc0118f0517b204f4043848919fe33ec033803b038611bc01380f720be1a4436a811315ba3d4c0d190ca8227231c47d837f0d9e220c3a381330222044c8fe40f781262c2c05388bd01b63c1476d8bd909123aec00e8beb087e008c09e8087053e50643ad87ef21261d5c79d875f1fea0ab403381c30846106c212867b067a2fbc46388ed02060dc407b926b02b223c417a8709098d2fbe238846308d241ac56e4beb9e0a3b6c5ec8b0b1d760ab48b54b0b97b200ec45e8b0b17d63b6c75d8e2328320ab4065875f0eb6352c6bb87a90ea64cd4139871f212a08ae006810304552fae0498bd9117a108c5f54bed8b6e29fa585cf0517b2024c45e842316162fae06b80cf1a963652585cbd9012622f45f5935b0eb220345f68bef01962c2c6a593771e212fbe8bc80da97db03a47114beb9db62f641588beb01d238ca5f5c47100520aa42db847108c600a400e94de97d3008c7e04ab788e2118c55b4395a54e0e52384c46f0e112f7e231801d01412f7609e845126292f6e2318dd3233e35da5ecc4231ddd22f62118bd9117a352c77748bd91622f6c45d88bf0bde177c2f988c1117a228ca2e8879109a4f0a5edc8b10bce22fa5eccbd908a222c25ecc01d004645ea578caf114fd2f5e247906e847711e411d4bd586a63f325e9c19110892f0e6ce816d1ba914ce0c88532977718441d28bb9a61a0aa25d7c0290551) (q (ReplayFast.packedGroup 6 0x2cdc1e38427084a24f45fd89c7192d1f061a184231dd60d2441443b59b020f1c1da8349132a0d0c2118eeb127a25a435187c11b12266a49ec3c1133a20a6311893c8f83265410b8029003a25a412193990bc21f044cb882918a50ed61e3834908e235946c983b52151364e4ce80f708e200a400e823d0bda266c5ec8729133e34dc7c14d6588e20ee48544b37878e2cdc23883491aca22f44ce4d89805200742f285f1048136061a48998966f2cdc6b2c0f70686108c77586ff1dd12cde2388b37078e22f601488bc966f2cdc07b89f10e6227d41a48bd91abf11c40148d37054935162138423044608944bb89df0d6a171a69bc47100524f9437882a89a4f1aa42634cc5884e108c6624cb18206238259bcb37005200746588d1b0482347e2f889ec9a3717944f64cb1878e0d0c2138423150a32c4662c6a70b8d2a162388029150932c659b89df129e11c401489770d463c9411487c1105227b4152865313ce314e2c585a4966f0d0c23880290d4a1c5c479c6eb0551239621384230b8e17b4a6643c786920d0c07b88ef18a6239447d83c70e721ccc47e88ff0d4a4b521e3c3c711da239447d86c306521aac82f8791142d0f1e47a88e511f6314c211842511e6231c1e388fd0d4a131c59b43c78662239447d834911de03dc21384250dee1cb447f83c71f261aa459b48f391ca13d447d48e598a60d24477834301ee0de439b873b0e6223f447a88ff25aa158435788e511e2157481d88f298a70d2447780f7084e10946298cb111f61cc447f88f90d8a32ba658c34911de314c21384250d8623e4657c28317f531a66c48bfa98a703dc23784630aa623f42aa873709ce23ea55dc9eb13de1ca44f6478f8e5e27aa31fc46f0d521e3a1a4c63f06922aec0f888be957711c40148c9b181611bc0138abb02b6079c45f4abb91f211bc231842300fa314c2a949458452212248ec463003a0292475c8dd01fe25ca31fc01d00520d242388463157611c4211802905520ec41d2891c869311c42318029003a2aec1a48c5b0dc60d541a1894515960a0c07b8c69129a18fc4a7872927fa254231fc427084610941df8bfb0c7e23aa4a2c34908e200a41c686e305490d261a183490bde17c4605846f084600740118027082a31a448b893f114e07c40f381f711d6056c466808700d206bc68f434986860a0c6058349082a31a44a281fd114d31a621184710052007457890a9075e50124a2cc0b01ee109c2118425004e25344a288eb0e5e1cd44a8894f0d8a2feca46807c9817118c00e8c0a97df108c592c07d0b122c92578d2fd1b752b2e238802906120a922d9c7df05490fe607b847100520a9415487df0cae0ecc1c68ca280fb2b2c03e434988e200a49f3434387f22fbc21283430506199c578834918b60f941748add06ca32bcaa7434995e231a41a1828307f22fbc07b8427084a2b741f1954f0b663e4c651834908320d54657c3a71f79328e6518caf13ae1ca44ea4caf8e5e1cd44fa4ca393e227cc39589d28693008c23481fd069132561d782a898f3242447a8981163e2362578caf1068531a61a182830d8629cc634834388e2118c1a1863a98bb25cc603c8dd01fe23e248ecb2511f10d0e1a18269180e2472605c0a503e2028248ec3f9077a0d0c211894b12e6088c64a891c969f1abc2634a7f91ba040c4dd46e188462d3a1fcc3f9068603dc49e8999050609a423884230052301c15486e1132a29fc1128c968dc3109c21285e50c6216cc4cd899d1f261b82603c029003a45da329c4270ca63c9a5a7c2271d51271e6c08223044a25c231ac98d0c6a17ac5ec46358bce17945ff43f988462fbc1fc8eca8227044c4d743f9969e0fdc1a1826917de03dc2138423003a109401183ff05e60fe46518635138e16dc2d98e6f1f2609cc6a28c0717b227b42f58739010e13d44e84c078b6616dc00e80230bce021c1e283850679271e2118c7914fd18d61ff842318f229dc6058d130bca29fa1fcc34305e62d3c30e80f70c6a29dc6058d130bde17742f283f90f8b16844fa873313a9168639c872d13ad0fe62d081e907f11686461872d11890fe61fc83ff06ea09a4211801d0046168446189f5135e279c48881f90d7a093c470808700d2044460391d28b430fe41ba826908460074011872d118a26c44f489e1122607e435f824f0d36162c47180870b4201a40888807180e1e7a31ac343169e0fdc13480f708e211bc2318427084600742128023004e1f1431a8bd913da22fc2d985eb0e723e4c4d589d1130a07cc0f481f911f2056c48688dd010e051c0348d368f8b0d0c5a78c6901ee0ffc17883f7084e255479493e513ca1b64378824f195e1f1462e8737198a15744608987121e271c0f98117033e23ea3e2c9f1118626244ea81f303d207e447e89110f8a2382657c7390e7627c2604cc5d13e21cec4ea4b4f98122d3a605c73112a1302623880291a1d2d3e1a1826917de03dc2118b4f1812302c6518a73195e0ffc63c4ca399620ffc63d4c0b84d2324a604c423181229cc6588c0b04e6325a649c01d00463e52604ccaf181209cc64a4b4f805200742db824286872d3c1a186c30846332453948e789ca26ea1a1c343169e239c578c28314e6108c66648e788e2118c31c434386862d3c07b863115e216cc238842700521094421cf9305510d0e5a788e7123e) (ReplayFast.packedGroup 6 0x236c3d8945488031a6c311840108561e4a200c92112ae10044d4479392b2248c4dc840185de0dd412682250b161eb21e9c24901ee109c2128a7712c2243427384dd07a626ec4e286c10f26276c2f686a7125e13d47c98375049a0bc446e898503960c8c5b484008f2701f4215874d89e226aa3a4c24909e224fc03e87378bca139c4a3842b12810f36485842b120d092607b873707ee2f6425b8249130e0e6e37893e518b509261cb8adc83430684327865713ca09544aa41a1849203dc5ec84270baa279412a824f12aa30841f9830505d2029c0d0879307350f1e27a8086876b01f407b893d136a17941a4c42b13950d0e4ed842b137505ae35b84c6820b2cbc4b680ff11ad01f607b8349076a05ac1a183cd00fa168408284e7078d041607b807d020a0ed41e6872d12ee1d2407f88e08e9305ac07b834300fa0d2427a85a0820b0ed40b583cd069225a407f810511a613bc4c745a18f8a267c4ce872b132501f61a1816b069203dc03e85a10e921d3240cc81913311d2614188190e9116862c1807c879b11c40148d0f0b4203dc1a183cd02d629dc2f88c550bde108c00e802313ea1ccc4ea84f5010e044c6b445a181ee0d0c1e6847108de05ac36183290d56417c37a85a1075221921e6c16b0d860ca4355905f06860ed40b1834901ee11c42318469133e2674395899320d621921a1c3cd02d60ed40b1834308de118c35286e5187a1c5c19482830b06153c27788ea8b4b04144df43cd876a16940b18349079916960b583b502c611bc23184270846109401386ab1f26057c43285530b4924f64f6873913a123ce8308a1690cb05ac1da816308c6285c8308bee90531ac461e47fb8ff621920b5c34901ee11c4014816b17b220a44cd899d0e52267c47989258de24f9415248f3876a058c1a4882901ee05ac4ce899b0e6a264c394899f100e0d0c2118eeb0dfe1be44798ca9120923ce4bd816308de118c2118147073a394c3ed85550f1a05e40e2884b89d2234a414c3b502c6118c00e80a5076a058c07b816b181212dc5f7880788de009c2b0815a896f344c39b873113e905ae1da816301ee11bc211802702d612dc19486b1076e057c61e88070ff62c940b1891c900f0ed40b18463003a02941a480f706521ac461e899f0e5e264c01383b502c611bc1db815f17dd1d560fc88ae8c6b1b14372828320bd12de1da83490846109425b89690c6a04145a7898e8c6b03dc1a483b50e9218d44cf872f1326150c3aa47498506266231ac6e50d8a417c3578754896f03dc2138423084a1cec39884b70d5e131c2a187fb13a21b1437282831f6912de25b807d876a058c2318423003a01f41da816308de009c97045a582c6118c00e807d814a01f225bc3b508de118c0b1854f084e108c21280270e260f1c36285611f262fec0ad828318be24340a38984878f2704082897882d70ed41a480f7133612dc2d28543137a0f1c07b83b50692266c25b8543137a058c2378027076e057c0b583858202237a0b5c6b10652058c2318427084610941c2833d17f64184630816b185116962118425169e11c401488f3137a0d0c1da87170d620f1a25bc7fb13a61b1437289250506417c35786b1137a0f1e0828974876b0d2407b8427084a0f1c59b83b5096e20a431a85a50a8e1fec362874913a632bc492474981ee0d241e38b37076a12dc41486350b4a151c3fd86c5084e109439d8caf13a1169610b8c090a8a53345ec85e90bc227942d2884b100e1d2443d893d12ea289c4f8493d8e6e4b4c4bb45a5927a1cdc4df89df0b161a5c2d2493d93ba27c434d8c52905312dc31a86b9805200746128244896f12dc31aca85078d12de1a184230c6a12dc4148eeb0d7227c4311894c8d7312dc31a859510520f1c59b80f7076a30242a286b90692109c21287370e6227d47c983c4905312dc1da8b37078e03dc2a3882912732744492c73b13d520a607b83b5096e0f1c59b85470ff61b1440ec427084a32ba3fdc7fb13ae1cc44e947fb8e761ccc4f944b78ff612da40cc9ef0e6627423fdc6c3166e0f1c2138423084a062c634474d8d86109c2128bfa896f18d41da84b712ee0db43518d1f1266089c4f685dd13ce162c2d2884b0dc31d2419a44b7896e0d0c2118eeb0c6a188c3708938896f0ed407b8739166e0f1c25b897313a215144dd869f820613d446e44b78c6a1a6c1da80f70e722cdc29183c70686108c77586f90be2246c49383210a8a137449189250d82127c25b8819103a1d343a48599144d18d61da8b37078e0d241a180f70d3e18d43fd8cc513be25c439c89cb0a8a13d420dc41b136d1fee5ec8c210bd2277c39b89dc8d3f109c21185470d3e124c4e5873b13b91a7e21384250d86331465789da8c6b0ed459b8523078e03dc31a89df12e21cdc39c869f13ba272c2a284dd136e270c24f84b7103a271c3a48a268c6b0ed41ba8349068603dc21194ed198a2f6431a89f11a2625d49f28b7b0f832d744a6463581ee0ed439b89771f52253a1dac349068603dc2138423076a1f042ca85c7198a1ab435a8635133626745ec89690e6a3bac2f485d725a6247c4cb887911023ea4127884d0ff6173ca5d84428f832cdc1e3834901ee109c21289951b020a0c3e0899d0a8e264c414891f0be2266c397899f0d8a2fea414c349132a1f044ce8343084636047758283076a))) (q (ReplayFast.packedGroup 6 0x1b7c63c41e581ee1cd40cf81c303d607f40fd88bf1142231444d8b3d073622b20cfc19f03ea07f444f419f80520074011802711ea07c4a16409f83a211c4014899b192a07444cd897507ca027c0cf88de813f03dc58589d303a2266c08989f308de118c00e802703ee07940f7890f02b623ec2a9809f0a5e0e6c4c381471695067e46081f11655044e0e880f70e320dd46518abb02261ca44cd819f046e0f960fe88c0846f03dc394822315ba0f8c4ba841907620e2c596419f86ea074407b81130e52266c38c8abb194611c40148381033e1b8c1d782aa84470c4c460419f81ee1ca40e181eb03f607d448788df11f604440cf83af130d067e36d819e822703dc1ba8719194607444ce8223137e08dc27988e1022607d41e7c10111f9044e0e8899d02260eec1e780f706ea1c6455d81d1133a044c1c086e3194608dc237802308d2009c26d857307ce10641d78313017e547a1e7c0f706ea1c6455d81d1133a0f945ea4237844626fc0e8899d02260e0407b83750e322aec1418ca300fa109c2118023004e30dc21589df0d6a0ed41dd84b7009e55341b383cf075e08da25bc8fd137e0404470422386ea07444ce80f70e322aec11183e58626230a111c71901ee0dd455d828303a2267408986b7076a328c1c0822308310ed6238846f06c20f8c2af422383fa230a089c37513e207444ce80f70e322aec651897706e6044c1c4830f0bc2279c2f489df279621e44268a6912ca0f94180954d03ea238407f88fc822724cc1ba8977022624cc4ef822713e21a641b993cb288e21ea089c113137e0dd44f889770d320dcc19080f70e322aec65185d713ce093c35e84e909a61b4447089c910f204544268f9f0e3a173a089c37513e225dc34c837303a2267407b87191576328c1da89e70da221e442684b71266093c26585e70446044c46185cf071607ec3ef864312c9132e2fe84f3196112de07b83750e322aec03e85e90be6277c2158c36876b0dd407b8719157601f42eb83b4883707f420c43b593be10ac2ef89ae84470dd44f88699103622043d8837325ba088c4a743758e320dd41da83cd86520f321dac0f7076a106c27389bb0d3e25ca20dc9ed0e5627421dac5ef0bca0ed44ef871900fa11bc23489af085626fc25b84ca876b179414183750e3203dc39583b513960f3427a85e512e2139c20d43b58bde03dc395871908de11a41da8401096e26d4265c4d70ad112de14183750e320f3427a84e712da12dc11384ca896f139c2f284b7099717c449144b791ae00a400e802304d201a412180871aa910064d284e713410ed607b872b05060dd438c807d085626942ee85f1135224841e6896b076a13744d143b5844e0dbc03e842b0d361b6c24f86e107690f36361847108de1aac82f83af0de90ed62c586bd0cee0c84191896b075e25f21bac71903a201f407b85a109ce26644c785e509e226541a5c42b1319074603e80f707ee074438c872d0b4212dc53b84f109ce179413fc9af049326fc21589de83a309244fa80f703a20fdc4f8837904fe277c34a837514ba0d2a1bac24913ea03dc0e88c0907ee27c41bc827f13be0dd45ff84db13921a5435d856107de24444c483d50646045c3e380f717b20ed42f98c2086eb27c403e842b137e4f2c43c8f890ac2244426684d313910d2e5ec86410cae193c4aa89e504aa224a13fc27f01ee0fdc0e8824913ea2f6460489f106f20dd461083b527ca1584378855d122226244e483d50646045c5a6427f81ee0fdc0e8824913ea2f644f8834b06ea30841da8bff00fa25544a782f106f20f3413f8a670882085c6a2866d1da50f361bc87ab0f661f4c44286d1084e109433886911e623e4c4c443b597b2093c12689e50ca625521bac0f70bd22f621a5c1d101ee0fdc2f38bd883a3092468d824900fa03dc4ef81d1069624f20e8c24913be01f40e889d5069713c44d7842b09ce26fa0e8c24913ea17744f389df00fa109c21285f10bde24cc4d7842b137e13bc35488e11f2607444c4824f0d7e0f4419184ef11c20ddc03484d7139204547ce8a2085df1aa41e6424981ee109c39c824905de0d2c3e2893d1e524f942f289cd0cf6272c2f8892706ea093c2f789a5076a13bc46c8069165225bc1e6c3871b120cf21a5c2ef049201f4273834b080213c4329874909ba4f942b086d90de213d42f884cb079a0f543a689231372235c4d9869d12fd1d36215892913b2236c4e189830d3b0dd4127811506462d32265c9211342269c46a89a312fa26a41ba824f0d3a0454360849f06460f447a34401869601f41a1874c869703dc21384250bda1a9c2ec84f50bca29dc4dd892f11ba278c26e8f9306ea1afc12789c5130a127c08a832307a20d2c41284ca85df092407b807d05de1004273856114ee13c42f287488b97172c4d443d392b2248c4dc88d7136625fc17886bf00d204541e947499362278421589c0880303dc39c893d12b617c407b893d124e0dd412682f10bba17942f789cd139626941da84ef2782236442a87b328a90bbe12480f70e720bbc49e895b121217c449382f101ee24f43e28427084a17742f789cd134a1afc1da84ef0d5223647c9811100d226041e9c32316210bbe12483d30be2092427383d30e921794278807d0bba10044db895d1216269c49484dd05de0dd412689c3022e127c26584f51046) (q (ReplayFast.packedGroup 6 0x10641c481ef193e258a0f7c1a1022e044c4f783e9013e10641c0897503a2318c1b58b5d129505e60d0811b02d6045c04f8463003a008c234817912620e241868301017e028414e8b1682f3068408d811313de11c40148269054a109c64f416b822e044c0d0811b13de109c349816b125e0df436888790fa605e464f896082f3252c5ae83d912e60ebc4c2416b822e027c08989ef03a21a4c4d5816b05d605e4238802906020a920bcc4270716318c46e92db049a093c4b08f2913c505ae08b811313de0fa404f81d108320e0463189731f52252a08dc1a1022e027c089807d0506046c1c4830f16fe1784180841913e627a44b383e707c60ed435d869304aa244c4c585e90e921adc4bc837320aa0d2a08dc1a1022e027c0f7827d0bae046c498892b02d61a4c35d8f9b1a6e0dac1c583811232232448d825506421b4443c825d0ac2240208dc11b135a0df445883131f3634dc49f838112ae2d744b5411b8bae0fa436282830052008c0bc838b09be1b8c7cd826706260da408d88c10d2613a41118f890ce5088e45a88a1107e22ca0bcc5d702f2237c1bd82231f3634dc1c089630f8225d20bcc01d0046021c234869306fa0c2415a824d06ea3e6c0bc92db05da229c1a480de82f30e040bc88d086eb0bac18992db11350c26349837505d60c24467895f049e4b6a1bacf9b070234dc4a98fa9126d09f60f781a1022603dc4f98c37126a09f44bc8fa912a10bbe07f88fe84fb044c0d089f30d260a0c08b809f08e211bc1c083af0d6a1b8c37a83b512ce417c20c824d06ce0bac02792db11c507be14181a1022e027c089807d01ee07bc4f9874913c230dc49a869304fa1b8c4b3824d05de25e435b84e9076a238c20c82eb25b50bbe11382ef069713a447142ef969201a46ad427d93c227cc49a838b0702238c4bc8b4900d2089c44085fd0f62194c13e896683df0bbc00e8023022e027c0d081ef0716021c03e834b01c2553c996434b83de0e0446088a311762d4445542ef9596045a0f7c6e31f360c4c46088a31176229c4548693044a2c4a0d0c117013e044c03e838d03de139c0d085e509e21d247cd831303e906860f784f1034108de4e38929123608a448b41a183de139c08b811303420f344e0897909ea040c47141a183de139c08b838d0d86027c03e8f9b05d621f455b8237034224745ef83bb0fbe1ae466282ee8343027c08b81ef071a3e6c361807d05d621f455b82370696139c1ba81f503de045c04f86a711ca0eec40381a1113d0dd604f8117071a07bc01184690fbe03641a4c56101850bbe1778349085624fc4ab892103ca25aa1a5c01d00460f1a1a4c95d1252251c0f2897085df248c4ac894103ca25b211bc4e700fa17b418681f5917622c421588b283df07d408981ef13de109421386a91f262b720fac1ef03ea26ac04f8117071a044c4f78f9b0d860bac43e8ab708de118c2a68237198a1ae4353846f084e10940138f930776057c48e85a311f108de1a1807c83f70d244da41f589ee13ac0f78029003a07d44b985f50bd6090450b41f594fe07be08b838d022e027c3718c5a83cb0dbc5ae417996ba23320b5c3131145045e0e8811712d205ac4cc85e50bba07ec4ca899711a60dc40bc85f1123e093c59f417983a205ac0bc846f08c62634275854d03e905e60b581d1022e25a40e884e7131e13d408188d282d7074407b899b0e6a264c08b89690226267c2ae8561132224140e8899b099a209444192d2822f044c0e8899f0d8a03dc2138425065207944cd8735132605ac47781ef20be3e4c36c897b046e26442b0890502f20e7408b81c50fae234c41084e90992263a11bc425084e044c0e8899f03de3e4c0f2899b01ee1cd44c9816b11de159c26f890502f2071446941ef83a207944cd80f70e6a264c0b588ef00fa1adc35a898f132a10ac5ff84f303dd05ae0e880f70226267c0b5898f046e2ffc26d89910ac2241408b81d1133603dc5ec85f329fe308211bc1d102d608dc4c7416b884610942a2816a846f0744089899f00fa11c42138029084a10ac4ca86b5108507960e8899900fa17942f782ef069626520d0c46f08c6139c2aa88f30b45027e0e8846f08c6027c0f281a1132626640fd88d3046e23bc2a9852f0be217bc649891f131a01a46b8434b8696263a11bc1d1013e07940c581f483f717944ca807d09de263c21584f7131907d64cc85e5132a01f40fa898f085617bc4c641a183a207940d081e503a2027c273875511de263c0f7c10111a507962c381e4820b041446888ed020225b2082c10511e2040c46341e583ca027c20a8c0b03dd07d621184251a4d07be2f2954f022611c4237846300520aa41d783b107361ae42a988ff13ae25444bc89e10a5e08a452d41e588e211bc231802905520ec42a984710052325423884630c76302c04f80270d72331431f948d129623e44ed951b0c4639aa0cfc1ad28c5027e07b819f03de07d404f8735022607945ed41f5862607f458541ef83a2027c07b873503dd067e07b809f0e6a07440cf81ef8b0e264a0d0c1f3115d05e6013846f02c20744482897b0dbe03dc39a899311de0e740a387d70fb61e340bc8531131e212c1ed8323022607444cf80f717b204440d09364833f03dc04f87350386044c014801d0046009c0cf816303ca328c585942d07d2079c590839b1302) (ReplayFast.packedGroup 6 0x8c51e8ae125950f961e094cc8657160c195438f91fe23ec39888ee865707d41bf81130d5a17a426f80f7003a1fec1de905884b70ef4a6641f586fe07d424a85ca83eb0cac1c7837f022e11c423481f503fa0f94300825b17d219820fac32b071e07d41bf81170a860fac0fb85a1822e007407b84cb0626038499480de8a8707d41c786af084610942638155071e0dfc07b881d0997132c4f7432b83ea0e3c19586af084610942a185a1022d172e3fd80f6865707d41c786af084e1094195842317f6131a24ac1f5092a0e3a2d0c6c72a0e05521fcc36f16510e3e1bf811283eb0dfc089824d06fe1d240fa847100520e3c64d86ce871f1cc407b425b8c02096c2fb437f8b960e3c1bf83f90c02045c0e885a107d20c3420d45cfa74e336a2e5c37f07f213da2d0c1d1071218022c5cd7308823c022afd0cb0c0115161a1824c8a27151407b44a5884e109428943f9871e0dfc126832b07f20d0a1e6c5a309490cae1958adc871f0dfc3628117071e1b9426983cd06ae21f417589730abe266459083bf180d157e1c7837f07ee134c43e80f70a8a0ffc2c38c868a87150c26345319e520a9227bcb0b01ed0e3e04f89ed06ff1b1408b8283071e0fa41898b21013e0dfc26988e113e213dc4bb8381075e0f347cd89890db2070c0f381f112222c7c47e44f78506134c2388029124a0cc408b809f129e30e47d4893286ff0e3c04f811706260fa4590849f129e23844f889df06fe2d2434a887b0f7e13dc791897689ef11c40148c94893f11c40148f8705490e3e141849f03a230f41fc84d30d6207d41c7896d136e25144a0438f849a1ac408b842b0b16212408182170b4207e411b8311071d13269358f7129e91296478842b11ed127e141849f09a6074224fc49f049a0a0c4ca842b094a263a24fc283049a127c26480f71812134e3568c3c89930a0c4e5842b136a12961fc81d0893f0a0c07b8c090e7630f435786ad03e90df614184c8849b26ac141837d049a127c25284c989920742252c24d06fa26344d284d31359127e4c689a513621ccc07b437d849a045c1be83d7093e0fa459089ab050630f435786a50a05127e1be824d134a109c21289b113560a0c07b872f135a1b0c35284098d1e1bac56e4401814a28f21ebc3d7022d0f7618382a487af0c1c62d424d849a26aa1bec09f135d0de643e82eb083109361bc8921049a26b41be809f135e0f5c4d386950da222043d889ad1242269c49f8b2312ae194c2fe424d9242045c1418575084e007421280230d8613d42f284dd0802027c46a8087134e268c35089af06f60454360849f0d4a30f434789b10db21bac4be832307ba0f944c684090616255c12694f91e61102604f89af0d860a0c539809f135e1b0c1418427084a1a9434786eb12fa0c8c36c85e5134e19bc32085dd0b950f9608b8463003a0c4c0fe80e1077e02921bcc3790be226b21bcc5e1022e0c44141809f135e0f5c4d38379131a07f41c48c3b083219bc1b08a7286f31a5404f89af01ee0a0c1bc87310da226c443d8c3d0f7e1ac44b58f25127d0f5e08b828308c61ab431884df01ee30f44d88731131a0c4c0fe83bf20c228f20fac4091379045e45f83d707ca07d445988bf0506045c3578c3d0a62129407b43e589ce0f92204c9ad085627720fac4af00fa157c1eb84f709ea10240fa44f78abe0f5c2e784dd09ee1024257853100fa03dc45d874908561cc44d644f78aba0f5a204c53101ee102445f81170d5a13da2e7c55f095e22fc1eb83e509fd168646a842b11b5157e29883d709e213cc2af837706f2237a2afc1170abe168435688ba8b4314c445f80f70b421cc42f389dc8b4322fc1418117187a179c4f0458b8d5a1ac44b8455f8d4214c42af810311be1b44466887b0f7e3c922afc1170abe25d446f8101078223ea2afc53101ee1cc42af88bf0506045c468882911c5157e08b8101113e0f04455451386521ac434744d38e7603da1ebc4d301ed0f461eb83d11315137e21384230c62171a269c4d30a2622bc26f88b88a8b24e44cc4513822e1a9428988b88a63134c457451389a622bc08b8733117e13de31a88c489bf1cec46044d397d6045a266c423084a131a265c78f13a113263528c3c892b108c2128543169d0fae35783ea87f31abc61e43eb884610942a584c687cb01f42f284f103e90f362138425065240a212dc42704b50f1e1bf837713350ed61f591d683a3074404f899c8227027c08989f4873b085c6a2427d8a2609f21cdc6a711c90dd630892ec83af1b140eb437385b654621b5c3f7264506860d0887c869700ec21743498e56512a187c38d1f350b9623c929c829f0b940a7409f8dee027a184c02f10e90c0614f849485df144ca61427d8d1248f212ec17f2111095601b90308447119c92b41ef9bee431a0e2c61d282106861588c2682f305cc637416b80624c3a0a4c4871b0d051e01c92ba8237070c0a441179186027e07b81a102362c2c6518117013e11c4014814707f20fbc154414781ee068408d8029003a008c01388c10e6a50b208dc11b09e6045c089814711c62b741d783b105de25e20a3cd5f0236045c04f811313de05ac4b983af0776261447c880709e623740a385611219051e0e281471c7105ae08d816b09e623720b5c11b0206239a08dc1a1022e027c0898427023627bc1f4816b02f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0854117a51e052208ac6a32571044e00e825f04ca00aa07dc01d07e603ea082c037035e026a07bc08d14664c82052c0a502ce3f42052cda31c71027e02f826681170e940be94d9055501fe6f88eca80fb181440286268053415c71c40238d9213e200ec07d003a008c0e84027806a050a011c09f0046007401389f109d600740fb4027803a008c365808b004e17cc276893311c2179c4ef8b5f10f221342ef93c313cd009e36580a50046139c272808a80470fdc00e811700460fa4013802907ae01fc20d809f129e0e0463189f11f5225da052c01d09ed01fe014801d004e13da014c023003a045c238802907ba027c4df83e9022e0c3c59081f1079e2382013c023003a045c189809f004e17942f7827e804f027c00e847108c6022c4f885f30bce18f43378657126626fc4b2894f073a1a5c5894023822600760af8023004e007403f80f6803b0efc08a8105004e008c0af846f08c6007407b84cb10321b0c35281f920be13ac052854f06f223e208ac15f0bde045408280270046045c231801d01ee1fec1898400822b04540af8105004e008c07b87fb08a2168208ac15f0bde0e1c0138023099603da082c0270046057c23784690ade03dc08b81e700ff20642f787fa804f057c011807f020a045427984e5077a13c407b838f004e07ec398838483f70404471411580fe057c27984e5077a234c4c784f1078e136c4c88115077a207c4cd4105878201fe03f8471117901fe0af84f309ca0412013c9c1137a1cc44c7402382be10fc08b84630052007401184690d8a1b94252822500fe158401381fd077e07e405284d3147a09141868307046e030c00a8db4804f01fc112849f08c600741248713004e029447c88070b0e168a013c07f0ac211bc01383b902c207ec12042498d8a1b942528427084a3e4ca2b92d48483045c0f98547031d07ee03f80f702be15d424f82250d8a1b94252843f0dee045c231801d014a07cc2a392d508a21b5412686ad271607ec12082490b3e276a124cf131d2e359c6bd41fb849207ec783424993b627ac4b9859f109101fe0af82490bea045c03f849f044a09341868512849b045c231801d01d24b2c06f81870149092611286e502be045c00e82490d4a30f438b887d26ce0bac22892ca84931b1437284a5044a5334124849f08e2109c01485310bf1092621384230925090675e92591c850896362837e83f712cc8b88577092d057e112815f0b0e022c35286c30482417c12682491a96057c045824d022e11bc2348a250ade135c0f388190bca07ea124c08b003a008c12480870be217b412d84090115096e045801d0046092404385f108e211a42f1865b022e057c06b80cb0d4a1b0c120905f0dd600a4212828b01ee2064a569064849304f40af424182be022c126811710fa173c065813d05d60a0c1ac835708e200740118469010e178c32d8346844b089404581f70d4a057c361824d0dca30f425285cf027a0a0c62e4225811607dc352815f049a045c00e802303e207b40f980f7044a17b42f280871032173c61e422582be045c0f981df03da022c0fb86a5049a11bc00e802308d2089404385cf187a15ba0fdc1fb06561b3a112c08b049a11bc23485f10ad6135c1a141f783a211bc0af811703e2118c0fe855303ee022c2118425013e089435584c7013e12da112c8fd011625dc31f85a482bf022c08b809f02be044c0e8830f062627b20afc08b022e11c4014815f071a16ca0afc15f01161a94238846304b60894372837d0c720f942a58716844b022c07b825b048217c42ee822484831254045422584b600a40af801d0482093404586a504921b0c08b8427084a17ec141868f0dd60d34367832907a21cdc26e874d136e248c1e9822505e60c2c751434d87d6057a12dc15f01161b0c1e0837f07350926124808b08e2118c12d86a50d4e18f212dc34d0492022c238846309ea138c12d81f908de11a461e8568869b092404584ef01ee057c0e886a509ea429461e83290bca2062124c08b09de057c1e6824907ca0d32124c08b09de027c361824d084e10940fc83bb0d1e0e6c352824887cb022c361824d03a20df4252839b06850f3604584ef013e057c126868b0cf60d3461e81d104920eec1cd434d811613d4277815f02260f041cd8329822603dc126874903f61ccc1df86ce82bf03dc0af828310fa07e464383ff1331057e1f2808b069a1a9419486c308de109c21280270d1e1bac0af870d07360f3224ac8190813139c2a243cd81161a941268463003a029426683cc87cb022c1a683878d860dfe8528a72869b022c3618117069a044c0e8830f03f20c4c55b437988e2118c234906b0b450d36194808b049a109c212809f02260e6c1e582490d523e4a194c08b022e11c40148387065216cc0e8432981161b0c1948427084a1aac204432b8e661d2212dc63d0bca18ea0fac1811fd9022e0fa837f022e109c211802308d203dc08986ad01162fb426581fd03f2096c1868be90712106c1b083e714e6030c06f82970b8d096e1bf80f701162fb4265811703fa07e40fa80f717da044c6fb86ad084e108c014801d077a29cc3bf41f9869a0d5c1bc408b83ea0dfc08986ad01ee093408b847108c611a431884df0bd20cac7d9825b0ff60f948359061071e12542d181f90116162c0558d2108822f0a24ac117003a) (ReplayFast.packedGroup 6 0xf9622785bd2ae10f762278f3e87af09a4145829f05f2434c89c43d387420b7c153415182a22164502439b8bfe44ec32f4327803a199c305847d081e0c9c561867d0ba24d342c94385a45641fa122c7250cc900a6014847f048a0e140c690dc805309147b6802886ff4af49bb40299d0200a4746839b070a010c122809d0a1612240b184b304922872122c077048a034c6a34245848a0dfc06f83cf80864d9a1c7c2bf258d0c0e8658894848b39e41bf80df079e09141818e811d1e3a341cd8c830086060c1c78e71207e2df414b82e121da22521c7c489055e0e3a122c3cf23823a34122839b011e3a4474783d707a61f221ebcc8318fa060c4058499087e3cac8878595097601f41578e710f221712122c3cf1d1a3a3c82b8e911d02107471c903d101609121e9c50b00510f3e8cc83ce87a311345c643cf80863fb40c08e390122058c240837f1d1a142c7408df91d2612241e3857727090f364068244878f12cc20e904d0fda1f3429c91310c0649fa1ddc01d08f647aa1ceca051d110e6e1bf8df8871f167c5848e92870f41d42ca807c86ff42141bf8f6d070e18740748e80870f0dfc7b6838510d62cc4743438580ee351a1bfc077018a351a059c01d00923e148eb820f14de02e40598a5300561bcc25585ae86fb119c21c437988ba19221a6d0fd22190d1e9d6936686571b1c32e4061a4aa005c24880c90cd601840508467265d0ca62a792b121fe4d2c28a4325893201be019880d1016203c3f68753085e01bc21642f3a4562d0212fd1e3052232642db825e84cb47243bd425f878208fa066c4b325cd01de03b8265064a3a04179843f019a3a3423b8328819b097c6d380cd1ce20cac74792c30eb220341598e9306871bfc2bb903509350cae1928e8105ca01da179c2f304ca01dc1928e8108ee112c194c4bf275a10da179c3251d02097c13280cd1d1a369c738818306523a3c9618759101a0bca194cc831fb90c9612f8da700ee099433580cd1ce2320c0c18441108e0054747936d0ba20c9c1928e8c864f0074305849108fa2c14860432584be500c6d34313803a012c07e847b05b21244189425f84be3a0403b83039906060ca5e42ab80a612240198a3084bf097c74780770c82099417580cd1ce2320463e84410b3e3d7c3f58f3b210a37e42448053147202ec05680af04da09d43b8425f80ee099433580cd1ce200cc64181830902182c31c82ab05ca16546fc8e810912071622094b280ef03347388e9104ca071412f8da70606110474091971d1e0acc96180770eb2203412293b31d190c0e0a380151d1e465c740425f84ca3a440e28df9238203340c1825f087e11047408f2b24b649f42ca8e8d1d1e0c0c12494ba860710fc92d8e8d08f6320c025915d221e014c73880331eda186c5358a151c720b2c181830b0f0e07bc4968a1709de01a4552425f84ca3a440e28df900a603347388c830306097c7478c23258e3a0415a82f58896012c23d910f22ba186c50a427fa1f252ca132c0cd1ce200cc64181831cf209942208e8104fe369ca0c84030ebe1d747f18f6105ea3a441928e8f049a3a3423b93b3097e16542dc85a9275218b428a92a915c50c9633385b50c163efc63893b3095e1bdc74681770a721414a6d42f584fe369c73c80cd1ce250643ab8f370806019c070826508823a04139948700ee3dac6fc93b3056a3a3424780c1032206ec8b68e3884ff09942208e811906060c13f94bd1d2109fe0c1826508823a0423d8c830096457493e8e8f019a39c473c82730c360abc8ab8df9091e1852132c0cd1ce239e4139803300ce09fc74782af1eb23a049488df905ea369c07091af1ed6099494442f5803a39e47478e71055e320c0c1847b24f60bd424882e30c2e0c4e23a830d88f6012c225915d1e561bbc90442f5a3823a4469f849884ff03347388e7904e6019c13f82f51b4e038420191af00a2014c7fd8df885eb09fc17a8e78860f00749dd42f5819a39c41398033252237e400e8481081e12446418183230a2b7c37385191f7909fe0668e711cf200cc8e0827f04be369a13fc4032511097e74880cd1ce24704019927d1d024ddc58e94b3101a12bc2ca87ed0e865142066c2f504be3a04220827f1b4e033474782911932334c3368015038a3a4416c83bd062d0bd613f8da704be3a0422080351cf20bd473c840301d20c1a17ac25f1d02110413f8da703ee1d6440693771d22100c01a8c8303060bd48d98307aa2a37e217ac25f1d02110413f8da703ee1d644068e8d05e71964749427f84be3a0401a8441148209fc148804905e64704a9794b285e729043f3827e85570324030427f84be3a04220803501d20bd46fc4265856a121463b425fa20639e44818e8f28d2369c0178c011d1a09365798e92849315dc74941c5838a421412441c5a10a369c04981c51d1e19b4308942f1d1a09246d381c51d1e465ca018e80838b07141598e81220639c2124cda720561d644068077049a092203bd02b0eb61fbc3af8fe30b2a01dc12dd1fb1d1d093612693b31d01093624394b080ef00bc2ca85b500ee3a02124ce8d048b2814749424181b2280a11bc48d0f9d08960be83a529c507f630882aa83f70c94193873c83ef100c9ad41f18a1621c20e8c0c70589057e1d6915c82874f2422a9312821f12bc9e3410b9da611046b04003821e)) (q (ReplayFast.packedGroup 6 0x8060c5840d04011eae1588b528f2705c40d7954b00510e5614b804508a204f47e0932500be104c19b839485bb185c14b804516fa42a47c183a121da0b74a41478f88fa52aa1f6c653276e0fb4422440b85b21234335814f05220c5c208840b06560bca3c6c5870e42460a3c3c44b0b0e50ec21c420d9f0a475c10691e68ccb183c332477f8c224ef23bdc47920e9102623c84088a7f0fd47bc453d8b6a11e4225843900363efc261860b0a7a14fc6384137826e06b467a470f8cda1c3a3b8c2d123351d563aa93b2826b0a74023844f01ae04d23aac5a903162b623a6d2a7161d1a9630b93450cd6112c175887d219e161c24682370cbe1c8439285d30d491d26a7581ae8e6f064428e8bba8513123c144829b05e51c7668491a887c70a7433682d1235a530418b802100360f8c44a4713822e3862387c0cf26011c36159921a8deb4ba425ec759101a12f2379c13f026e4322378ca051d611b9e0ba94d08dcb00dc57144c5808e113c6848477092210dc21c84c50b522b1a370c17129a1132e24884ca8dbf032c81b829f24cd1b6604493b7028204e45c386d88db73ed458746d9a6aa43b483c46d18afa1d42367d4091db51b2e84780288d8f0ab401c86c18aee1d4235dd4eb1c89140601c82ad0ea1075e2b585010daa075a087c5770936203458482530b2a043a35cc4650a3243f483a46ab88961aaa35bc4790b6a31c48e284348d57199c30584790b6a31c421a84390d5e006c29e853e8d5346047df46a5a54e1a8e8c08b0e8d4300e42768eda8d3f0ac4944464f8c9e38b234ec0f102c11a6639286608d2f00d4066469594aa45c2309c61315b11a4e03793768d233ed4a49468b8af200a2344c1871fc119ee1dc94d68ce7031493c4383882a0e0a338c17b20e1199628d84008cbb308c702465b891e48fa2e7c48f0b9d195e30b93b08ca711447c5464f81d23be2326c045041e2df4a8b801d21650d9e1b3836103824092321c491085d18fe23b84bf08964ecc21b85b9003218d625694b88c631244313c4770be10c9e248860b0cce4cbc1934623860e2cc22ffc517030a0dd22eec4751661173e2c18511203e11f4200847d0bba173a2f1c5e31f5e432a2fcc47f0be3144421745eb88fe179e30b841a8bcb12bc65645dfa6fa42522eec70f28f9173e13e91ca84671c549b3818d005a08ca2e5c47f0e2a06345ad45b3874a4f6a2c9d0a705520b8416e85928b4f0e9485d43d780b60f5a093d483246e432c26880ed024d16961d293bd055202d498645a18a1628722c9d237155114b606981810a59137e246840f09bd163ea20856e8ab30fe4086430d8c2e11ec248830c8a9f4214697430d85c63424186842e8a9749d490f4547891a4cc480f454580324a122a1ca051ad914fe246842309bd14f62e88ff88a271c64a9f44f985c60a9226fc48d265e3d5420044bd940a3b6a252c043018a047224bc2b5295d0f560a48eda80ef0244943402980ee351c25e84a50492125c3f384f91d1e39c42cf84df0052369c124849709f23a3c1ea80771a8e37c46fc935b0ebe3f8c01d866b1d261d443168735091a3d942ec8b9c89bf00a46d38249092e13e474783d50cd62e6a24bc4bd0052369c03b8d471d22125c7409199089e43644438e8f1ce216548f644979d2200a46d380771a8e09246f88c830306005421f84f91d1e5274738829d008a41641078cab16fa523c9928f8b092e48dc26f83170bae027a27cc2491e8612f674680771a8e00a46d382491be237e4244803702ee13b474943d585660f363f38e7084930f3401480dd00ee351c641818308a20f547488249052e01147c582e1207d092673880291b4e39e412480771a8e3f1c74081f70ebe3fd47f1803b08a20f346fc80dd08061d4425e8e8f0b3e18b474986170e720bfc17d8269056a4edc15244bd860e09221eac0291b4e39e412480771a8e3f1c74081f70eb220343ab8f3b0ebe20dc7fa83cd1bf212242018c8118fa0afc7a89261277e507417d805700aa0f543e888550b1e3a4a091c20f02460fb41498f8a849b123420742499d1a0f3401480dd1b4e39e403b8d4704923a048cc8e8f07ca39c401c824c84933a340148da71cf200ec1e68df9080609243a844a59f8e3a021e6c0771a8e320c0c183cd16623a04023844f09f212442898e8d08ee221c21b85b90b5212f429f853d094914c698e80988a270f3473c8e8f0052369c01b824c89f301dc6a383cd16623a042278e8f0052369c73c84031d2213e474690d9110e39c42ca8af689f33a441e68e791d1e00a46d3840302a23a4a1e6cc8303060f341938e8d00ee351c0148da723323a04259824902850f361e684751d190f3603b8d4723323a0473c8e910052369c0fb8759079913de20882f289eb063c56b44f3874e0aa2276c57729a113961d382a689bf0a7418582cb059a49b226dc48d085d134e14b84cd8d8e1b0c2fe44cb8a2a10ba1e8c04707a1007600e8b78898f00745eb44b7803a2b3a255c01d1635129600e8ad4893f0074326411f803a047a24bc01d1421125600e8a528233007408c4493803a47ca23ac01d221111c600e855888df00742d34469803a53ba231c01d246510be00e9048884f00748f54425803a401a211c01d0dcd106e00e915a881f00749264409803a3d3a200c01d08e900ae00e802a87d7011c1f4c5bd2089) (q (ReplayFast.packedGroup 6 0x177e9da8eee87c70f8c2afc5771aed0f8e6b094190eb220341f18d77276a11549f9453da76a35da1f1c66707c5125e30584910cd20b64330832b26da187419684098ba61c94144939d05e50c9e8dd8c710a0a2242124c06f00b23734690824905ca370c42e8d21088236f424885df00a20b8ca3a80be8493373430e832d21e600a412487791b8509266188479157e462a037c61d065a0164037824928321d6c3a983271ae2387480084410cce14f47744327a8321d64406875b0ea6016419384090882400432c8e228813187419684090d56384a204c61d065a1b1c1e8c6ab1ddd0c9e69486c71aed09266c68d2104e600cc17286511b8501be02c806f049235c476a91971f763ba2124c05900de09241e88327002a110469c850b1aee15dc9f943d180b201bc124861d065a0f4424b861d065a19a41f1855f08121234862875d1ec21d5c79d850b02de19a421f80390c3a0cb4305848900a647f40ca90e900520ad4195865f0cc21c9439086231dde174c2e88577224a0292311c60b22e5157e29e8e4e87c71874196853d1ad10f4630e832d07a20f8c24bc6ab1d950f8e30e832d0cd20f8c204c53d1c250f8e1f18d5d21890f8e8cb8e4e87a335a48cb8d6084930924a358ed5064f042c8d142498c1651ac2048eca814b161c3a6406f9b1a36f46e68d21232e370c0298489011e110420e8dd30aee01bc9bc405980b221ac052805919b60c9c05280591b96336c77f91990abe3b9a052c05910d60164052861d065a37c464e8db523323aa41938eb507c6390428586df07a20922052c05910d6029212bc57d0f7d02961f180591be21f3412480a504ae188c3ed9419055a1d7c7fa881919ce18741968807092e3c2a40cc0a504ae01641f187cd0c461f6ca0c875d1ec20ab46f8824900b612442bc87c123ca39823e0c5790f811f6e6f882491c923b5428583d18af24fca12bc0590c3a0cb46188818814b01643e683e30c3a0cb418380a51dd2339c1e840a59be209243ed8039014a50643ae879b02ea46641718cf30322076477740a5860e092430e832d1d9632e476a80a5008e2e3455f85790f9210fc12b8761095e3fc23edd1991b851f368e8805887c750ac02cc05907c6164c18391991dce372c70d8e8b19be336c77f817526121d743cd845110423b4c06e8f050f9a07640ca8e5887c70f8c2c9c61d065a1204333860b091a4cbc200851910390f8e02c861d065a0f8c7008d8d1042037470582ad0fb50f8e02c80290c3a0cb48cc86670c160f8c64e8db51d52114441080dd285e1f342c98eb51c820e5c41243e38052187419691990cce182c22883e30072208406e942f091a4cbc3e68593072e20a415694190da21dc43ab8e611e6e4f32414cecb1daa3924412d3091f864f321f1c4510052187419686670c1630c41f180dd285e1f346e687df8e8e366a3edc66714851dc63688f0a8dab15e40ca93708d67339c3a38c648c03122476a86b31c91178e259882523b9158e02181f480b3468402c44dfa26220c4a7d426589662e4202cc3070ee2466403380591da63acc66e8e1b1b963bfc66d8cdf1dce0ab49ad87570eb63cdc84987df1cb205bc20e808f00725214259916d01ce447c0848447033620a408683710ffe015c9e240598ee2466430e832d109a215402c8c9d1c023ad4244826525ca147c72042658eb220349da8eba80b346643b8884d10aa216470e80591da905667db82fa80b3339c30e832d055a00ec3a887df1cb615d4a0c875b21261d5c79b8f3b0ebe3fd46728059083a02340e18067035e039c26f8159021204341109435044e0dc402b82ff1ed6099409944df891a04f422886670c1612bc27d850309a21b5450b8a4f0bc6499c0ef86010fb6137c2b1922c90b3187419688591c16310c71194190aee1d747b087df23ca37b242cc859055a3b6c43285771c924b9491a875c90b3019c43a86c710b239840b786c726b61d6c84987571e6e1d7c7fa803b083a0234259916d01ce0424436882901520bea42cccff10b121d69ad875d1ec23b6c2bb886523ca3922432ccb910b3187419687de90ab384c7548ee91d961b1c777484d9b1a370c6e684891ba615dc9da880d209a21348f28d9a909b30c430e832d0a3d212e9da8dd28ee3035c3b8484982de3922421c047089a12ec58c483f8e2a2baa290c5212095147e98d851e905312cc020827b01361d5c414875a8fbf11443ef4829a1260882412d41b0a75208e0dd874e904319a414e84511bee0f8a40fc6eb067d20761268fbd2309206e0d9884490330b8c403c05b2a42114424886670c16197c8df80c30ba615849158567246e54c2402c05b052e01140a794828ff7432ca4147e98a3a40bc0b083b90c6d157e333860b09224cbc8ee8595234610fc3f482e32a521c9432f81bd0abd1f7e2498587035218022afc5d31512157a0ecc3ff0af607623edc48d08011806246866708ca54fc422856b28c61c8426790cb1f7a17ec30085d31511147e3ed91850a3e14847de47db82fa0dd23e6c60b074a164a3e4c4a9255638e23e3c18723c11f161ff857b17891f060ba94230ebe1d747fa879b0f7f0ffc839445f8d0a42cc7c1428d856a3242140c415041e0b3ca47845f05020a94146846d23191ece95386da8f630a5c09e83950a8a3d4a3d6c13d0b1208041ca46db8b121e9c44b87210db5) (ReplayFast.packedGroup 6 0x15ac10cc04301a24f3a0f5c18b0a2e4fd41d282192762097430c81eb044522869aa831e912b145c44a9018913f167c0e4489583220e9444a80b08ad73c0444f8dca84fb185c13e908a8403114482d84c10316161c5ad84610a2204f410094630ad61eb486584d70b21227e44f889b831653ac44d489f8a06227c37f8efe913f0ac488880370ebe1d748078fe31ec218b4773860508ba187c2cf8d031a0e3c5416e8ebc877b04f4180926681ff2e7c1de8a9701fe2b5a44dc2b110e9225615a8b8a907720ec59342c581a20b12281c5030b0e034409e92a521be3c2c730816d01a2061c50c45038a06016476d8893008e222409e85cd089a374c7118f110fae3aea449c889210601647888edb1ba63bbc711803b1e1645e475d9419290e1d5c3ad8f3b21261d347a884b302ee089c5a347d7857e50647b5875704d23cec043877d80a23d4235bc4b30809140e76d8f0f1ba63c1435b8502849f339412746b79112388c7e382b100ce1224785803702ee4ba49e4875f0eae1d6c3ae94eb1fc63cdc8498f611cc21adc202c50b01ce45b488f85390212043420283710fae1df437446b7895e14ac8738fde8a073c3c7828893111204f42c38f0b1ba633ec7118cff1dde00dc88882b12a2a1d6c21f87ef0bf63c44a3884fb095e49ac1ca8eba89f7140c27d86d709a21adc9aa90ed06d2432c00d906291273c3c291874d1dde16542cf8ebb008a4112448c413081a0da2446c48923f9093e1278f08910f53ac5e148858c0a48a2331c0390cc50ece1d99010910312cc71241c983924d6a43dcea91c26298477648799fea20dc79d824e90eb06bc56b4867855e0ac46d94651806a19421adcd291672380207fc0ff16ed0d6630284c880cb0d6c1ac8065084921968c39297277d21763a382e4834700d40e284410345187e0bb91dd0966187a42ccfc71b992156032802a90a3005c85847a3825a219a18fc65f063e3e623b6c2af056236da366d01d0389191e2538a7c8bf71b3413482bf0562298c2ca85fb0b9206d443188690eb21db47e2400990260024405407d855e167c03e45bf8b2a0f8615794ba801300247fa88370b7d093e1588605057e122c53186cd1ea23e9c930941d0c8e093c9e1805507c21e8a426c10d246214e2424d2610eda0812354c03b056234949d5460d8c1a183c35448439d7237445738ed889e3210c2d6877a89cf139c278910e908300e4a7441c5806a0712418c57d032a350c0a448298076045a412c16929f648c48ce482382ea4c247b185e2904300ec404481d890e4f2231bc47d285e1c540c6846d05de11bc31b480982e2045a397c0dd14e91c7e1f78ba08d7300d422080cc84ff110413f452182fa0dd629083748927124c35c873b0e662fca35cc49317961cbc5e3421982fa086234cd17d08aa13b21dbc15b02ba0edc2a04497979a2f443948bce87673e141da90f685cf12441738698836f133c4034059892e01640db83b30e3d0c1e291830686df146c35c411586de0452059d0a50165201e24788068f1b146c3c646df888228e2279c61b09e51ade3648b448ccf4d3c587460b807e2eba20bc41714290bc61788b10896f121ca87442da14a12da1bbc37716d108160478808836f01648bc866700b21e9c2db861d065a214436f860b265e4acc7f99273085a036c26786b7103a0a1412380ef040a06dc3f4c18f111906de0db87e8840b161c95381ad04092076333881c8edf06bc3b7481d8b6e4e8411f83b723ad20660aa811f0409201e0d8913c8fb7372c2bb8dcc8f9b00a474547799da6382c3008e788edf37340b68d9a8e9b3c2c6e991dd1ddd1c7e33393a100b11b7e305932f0c6e1c4451546b7863e1c942b946ab8a322e3a334c38929910ece1d991d68b2742e4395873516e50ec60c783b1067d150600c876e8a6b2bfc56282f115c9147e50582f1140113e685c8b6716c5125e8d38058863f0fd41f8866083c3077c0f0831e89272f9c5f18731178910b63f3805888130f2c1e483811f2d0c1e2bc8d5085cb415c72740598b260162037cf6d1fc205ec06f405980b201bc7594059860e01bc02c8d6f1b963bfc2048ed30926386c24b82e5085a3b9a24bccdf19b605d40b78e8b0a3e3962216c2ad205609cc3ad875300a608b466f8cdb025a3a2c28f8e591e0a142c259842c892701bc02c8d6f1b9610247698eff055a40ac3ab8f370c160b8c9de84f9054e3964010839702de142c85e90b0885b0ab4815875d1ec21d7c7fa85390a6a1ce4a06440980de372c77f80591ade00cc30584091c36014c1728ee7083a0b449de8e5902de142c0738540881301bc77f8cdf19b6372c02c8d6f23523a2c0ba92ad0eae3cdca60874f072e064489a88231cb10f8e861809a864f2b2439c8ac080df0c1c02c806f1aaa01bc75a806f1b6a01bca0182e51d51092623c8a15235a08ae00d843680df0164037824900720c9c6b883e31daa09cca0c82ad0ebe1d6c3d487ef05ca3ba4220842d0e3e08ac8d743e399ce124430e832d0c1619a416c936d08121982193c059049201bc24b83e328060c9a1e8c84120450c9e0378249092e187419683270aee0f42193c05907c600e4248860b0cce0c9c1399419055a1d7c3ae8ff51ec2124c21f86231dde0bfc1ff80290b0e2e4a311d1bb0a0a1ada249d38128310c9e333860b1d9611e419384931091)))) (q (q (ReplayFast.packedGroup 6 0x14cc8bc805d0a66093422c889309123c2475a82bf055a5064280813d0ebe09143088ff5106e53ac00d82a905f6396c1cb873306f24d22299c24d0a89093e78393ab0eae3cec3af88371fea33841278f06849b00ec02e84590c82016470e8ce71e0e1224158809715c604f43ad87ef1136093222cc45900ba156402c88991b1a37446e985770a65156622c805d01fe15641418c311b1a00fc259848925ce10fc6e987b10b21116622c805d112615dc0a1c4b30285116622c805d1c3e15ac711445988b2187a33fc2b10c76025a22cc297008a04f47e0802108b2477230fc05d28161d34787859f1d75178613490108ab3373c6c68dd31b6a12242cf82af1611151633780fe848b3c2433f8eb481a31a04787405d8a8a0344021927901fe151433780ff0506034493385e117ba017414f813d08a2010c30b848d0b0e0554a1393550489151677388891b96187c8bc8eff0a8a0ab475945458ab24d6c3ae8f610eb6424c3ab8f370076019c440817729d615146f745598c3e4d6c3ad90930eae3cec02c803b00ce3acc259817704f63c0c7a894870016015c2ac461f9dfe3c14780803b05621bfc9ad900f0eba11747b0861e8c771d7c43c87568c3316548bf45038eb61fbca9241598eda0ab475f40ff81fe466407f850302b2016430c8ecb1db2420c65c8cb51daa161c2bb8a0514ea203406887591b7a4b8c972816306ea392230cced302b303fc8cc81588bc71c2c31d415981fe420c07f91a122f2056428180ff111201642f18d8d1c02387471085770c31178e0ac850301fe016424485e31b9a37446e187db0a674ed4406880b209a3cec8f292610a66366a2f1c5e3057e502c75a8501055a506467586110ebe10fc09e8ff50fae0bec00d87330e3e0aa233fc2ad19d610fc3eb45e39d721b1c784415982b245e407f415982b2468407f415982b2372a2a2c40523c9056607f8587027a11440aa888900ce05646228e151c06389401d94190eae1d6c3ae8f3721263d840bb85211cb21adc2f141598b0e3bfc0ac8eb3055a2e4a0acc03708a203fc0ac8eb3027a019ca0c94870eae1d6c3ae826902ee3cdc8498f610a8a3b9ca4684b3080a39620acc0591e0503fe0ac8fc702b20b14281867f01fe05647048dcf1c3e502c78346819b9e387c75b86c71e0d19fe07f8f008cfb115c24d40ff82b20fac07f43fb8f220fec33c871687f7083c59a87910e2e19fc33e8a4881ff056416281591f8e03fa111c6ff00720acc961902725e903fe07f8ea301fe36f40ac8e090a06088c07f82b30072382c3608ed4844703fc769410f808e37346168c3102a2043c8018dd081ff088c6da82af0a06088c0ac844d1c1203fc42c810f821e0c062448d8c844705647e3844d1c1203fc28182b104463ad47008489021d088e01c8af328321d5c79d875f106e3fd47e3844d1c1204f46738ce119c6387412784890b0e123430b93450d460dbc390856f1c6219820f9c25d224e12bc3af93c71fc616548b240ff8eda05642268b8502b203fc7e38efe81ff140c3b686ff03e6161c09e80ff02b2446c14f813d22a2017c2268aa9008e2a041dc83bf0d02206415140ff81fe081a0f9c5030eda0564214806708921ffc3c08301044607cc5c942238dfe3f1c09e806701fe088c0e18b15151e2bfc0f483fb287a2ad2180c5030eda05647e386ff027a019c18086e91f8e088c56b46e9877e077c54b8b3b17060fec3744301955e088c593883b03be0fec3748b42844705dc44341598432056476b81591d9605641808dbd044621d4450cb311c1521d601d84890a0632d422882971bee21d4a6887b12aad21d609e8fc100a2007c2448cb50aee3b543a581af23fa06443d6430182b23b2c0ac8dbd1662088c28181591c1600ec180875105663a8a180c5750aee3b5475182b30b3e08060c581c882b30c0477583011b9e0c045988159065a088c10085028bf74d5481f4201807604f470f8cef0912080421f8fc1003e01442fd85771e0e1d2c72e81af28de47f43ab81911e761b6c2a445fb891233bc24d880b1e760b742a4cf511e1908066778499101a1d6497192e9035e07ac783415986023bac1808dcf06022cc4111832d0a06387c75b93eb28321404363875f0eae15d47838ff51e76062c1008f0d057e05649304201a9d6062c6778201035e2862100c48d28e2062c288857508a204f4a7584fb085e06bc2a48b2704021ce40f38afe86030c042fd8dc28c33121c57345fb84460c0428182b10b0e53ac5c985771dd2062c43a45a19faa1fb4574430188a217ec59882230a060c0414b8df71b1a30b424487b1072a16440d987ac8b23366c6e687db0ede12cc2d043018bf6088c2818451027a2cc46c68c2b186230b46da8489055e01f42cf8dd1161237342c4848d0a2251c430b842f09f615242608201035a0c042c886d7114117ee281822305624d6c3ad87ef0ebe3f8c2b58b310bf638746208c4315d238043d681b3072917ee228813d0562088c9ad87571e76140c2b5803b09121d442fd857502aa18640228fc1052e014405681911136062c3d681c90b2a54ca44dcce30ccf0b74784461988a204f415882230076140c3a885fb26b61d6c3f7856b11360936228857502aa120c75a8ce31e12093493584af09f6199c10a8b868ad700ec579425d82ee1bfc89382550eba117469642239da6) (q (ReplayFast.packedGroup 6 0xacc3608f10863f465c78641ad866a112c335887d091a161c1688617268e1a943e781ad063e159c09f9530872b0ad40c886a4868702740a38343049d0dc60bb833e8687363401781771c460cfe2bb86ff0d310cd60a38335049e00a41a190bf00b2373a19ac147066a0cfc1a18daf005e12240bb84ed1d3d0d0e85f8dd0867f0cd40a380d9091200c4014868b217e04b40b9866b2a06014c405880f102a3cec3a9879d26b201ac0ee82b524a50cd60a383351b1a00a4974875d0eb23d84406833f1c020acc1a18e22867f112c91084af24ba388a19ac17702e6362a0a3d145028e0cd49c78028866b388443e8333988652f2197c05919de52f2127ce2100b2387a0a3c87d14d6397c63282d105e902766b4824f028e21f41979085013a03543e393532a26061c00d91df08ce105419a833300a6523c15282b505964d6479d880b277e15d41038ccd254d0cd650c8e1300a6523c15282b505960c149638a01087e01a45fc92a713ed0cce0b68dea813b05ec06a91df013a119400c81a902b50cbe0a39085065e00a2188c6050a16121c9df9373101a202c210841f209a448c29b8f910e020c42197c147049e415c7098053090e4c9c72743118df61f72162c51d09290aee0c88f40849f35a47768147049e3bb40148147210a384c9c7946b1c9d0a4e3f38ea8849f061c8b1422182f6458a045c5b308e6022a0a3cdc31ad2088443e802f049e0cbc2438bfd005e051c336829318f60e74406875922320aec3e442938cda0b1414990c50622202c79d8cd5056a1dfc7274311940a335c2908e56858b4f445028e188577058c1ba41ed856a1dfa0a3c2c5028e0aec9744147890e00bc04686050666051c15992c3201e1d5c3ac880d093614bc292932112922294474831103da245403488ca86674f44378432f849e00bc1108ea91c263bb402c8eeb05661b04777424f8442093c197802f0af2093c24386e6865f0cbc3878028865f3aa477582b305c3054477742c59cde3a1c15981511d11093e1708eeb10fa0b149568759101a3aa4159824e858b0b14170c0591dd90b161628e6f1d0e0acc9618759101a0d0c74442c5999a46a477642bb8eb220345028efc849f0d0c77742219b860884127817722320a4e3ac880d140a3bba127d2e90eb220342a142218fce3bb20f9c487211d066e949851d0b49009685286110efe0e9415480250426085417494ad06c20d3c1f88bbb067e11943888c1f0c790556073803f0a1605a426f913122be07347c0413da5f649aa00ec20f23ae01141d6801d065e0a4c808410f80aa3f1c068c055058a03446de8055008e0fa409e80d1021d04f60688055058a372a068c05507d6034476a80d1111204f499986ce827b034402a844f2332011c7528edf1dba00e4159817701361d7c3ae8fe31ec203fc37f8eda81ff18b4314859508ba414c21d40d180aa011c1f48055233203fc068866e8277093c70e40d1833601548cc93eb058a22242278047085203fc1418067091a034409e858702aa0dbc40d813b03e63f9475a8e1d1e1600dc3ad8ceb268a53ac27d9093088a1a8c3b78e5b095e1ff43908a2501ce220c2b784d7021a4b4c0ef81e7143e2c020f9c587089e04f40aa836f103646649f58889044207cc7114221827a161c0aa80670912502c9e4803702ee449ca7584fb0eae1d6c3ae8e61095e086679b90931ec210120cdceff00aa466478082b1089e07cc782410f80aa113c8cc82c51b9e36d4157810e824b240c6da410f9ba6043c6e740559112049402a8eca824b086402a8221024a04f4228819b08fa1c540c585890aa60554235842c8337066c6de42718a1605bc98892e4844301546de81250442114409e858902aa03fc02a8283007609c47e087ad0f6201440c881af111a2282138c58903163a8c76b82458566227a110c0551b7a049402a819b9c163b5424486ce82b31224a3b412580aa3b4a02ec4871c21015602a80ff00ba45e4337405d80aa017407f8283207e0b8409e858908a205541ca405580aa032c092805c82674bac8dc405580ba0154841854480ab017486f80ff0506070c033805900aa2bc40ac8dc31c263aa46668039283233ac28087570eb610fc2ba813d088a3cec79b90930ffe51c43c084fb095e53ac72781af01ce04340848333286a04ca0acc0551dcd04962c4813d01fe0a0c0c591cf040e10349338451077a04947e94055883a03fc02e90df00b20a0c0e18067027a1624a7580551b9e3adc70f8cef19da33a472e808d00764fac04b8451035e039c3ab875b1e763cdc84987ef28e213ec2578431021a04241108227066650d402b8f6b02660aec7ce405580ba53ac2c4813d0316056407f90df00b20a0c0e18067048a366c6188c2f185636346da84510912167c15780e71ba616843b287b9101a126ca3884fb095e49ac26487f30fd6117430386091fc618b437e873905fe0bec138826b05760cd40cd805501590cd63e88b4d094619da122c03b27d64eac0e487570eb61d642cf859b1e763cdc849880d1c02390499d81af01ce10ac086810906e250d43e1833482b3017486f8059048a1db40ac8dd6848b01647808589027a437c07f828308a20554a3884fb095e372c281935a80bb0864444824500ba3ba222cc63b222101761228dc3048a384c02e824509120936a048eee848b11646e684591c3a) (ReplayFast.packedGroup 6 0x51c4288848d0cd612242c48cd5222e0ad40c890e3112e518c26787211e420e6ca3885d10ba63ed4052432980ba008c003887d06520dc4621863e86e301641b88cef0c7d0dc625f84770cd64ecc22583950b7210dc81580190eae3cec66a82b5065612fc31a4329865238740148feb09121d644068d871e150ca61b882d106510e561598c01193a0b4409943298b1212fc23b866b27660cac2dc818b06510dc602c8e1d1e0e0dc4244902b0eae3cec66a8395222d0dc6159831f8fce3ad202ec007004601746e1409d8b5216e4265405da9963732011c00710fa008c02e8ee90f963bb4014811b0b9e3baa02ec02300ba3bb46e18029005e2024777405d90fa001c0118eed1dd23d0c7098ee91b8601742c48053090e00bc7548ccd031610540f58e4f035e51bc07391fd0eae1d6c0c88f3b212650fc66a8129056a04247c184af256101767758053090e070c0178605145a0acc94687510ebe1d5c80788371e76335405682b50582064419c86452782214c41e81c30a2215fc39c818b082a16cc0d78ad08047001c02e809d00460c7ca328c01005e00a49d9859506e23c3475c8f11056605c42be886f08ae53421b8c11b10123c3a18fc4bf0b1211dc225831f086d008e04e9465004600a46e7811b1ba10c7e16780cf002e006c7a6846b08da43fc586854c8047027443e80cf08ee0b3c2c484bf2766112c2d485b9004610dc28a8017003643442a68f4d0772360a04ed1971e0e3c2408d87cb1d190176003887d013a017418f91971c3d0c7e02e83711c4201bc18f43719b1a017602e83ad005e014c24485110b06413c0b1911923fa1d5c0c88f3b21223354111c2b5026712fc23b94932766112c111405d80ba04cc1b891031d710dc667b8477145a1d5c79d8cd5056a4ecc22584bf2926088e2dc84370032006c25690650dd62992099c6050a22160c225904f240e058c42f8761223101766e886051862014c24484772766112c25f85950b72524c21b8019003612b402e8a64813b37343b38f091c3a02748cb8f06813b1814029802f22063ad451682b30ebe1d5c3698751201e20dc79d8f370b3a166466a80ad05820b0caaa86050c3a338467281c306723c2c32286f92782213c09987d5104e396c3b78f910a1901be1598ffd0da5017637b86eb0c4a41947f38856800f001c6b0800700ba3b2c04e806e82bb01349b185c509aa10e20a3c44b21fa10d2037c1471b7901760038ecb000e01bc02e8cb719663b64243815d1c92024493e8ed70c0a0744014868b02bf05a41d8415d9972012c23d887d0a3a06ec0c0815f02b901766de8ed9005e017476c84871b7a00bc5fe94eb005101be003806f1d95027643e8cb9297901be04e80070a4601bc3448778813b001c6de809d028f00bc02c8ed706e23b6a04ecdbd0dea3b6202ece49097a12a2018c48900b9001e04e8031028e42140a3887d1a42001c38e868b00b235cc3f38d55044635da1f4d1971ae5051e1f481471a5234e43a3914500510fa65358147800e051c6908d290abe122469c816f29a200e41e1c7e71aa9051ea358007828e34846ba91971a7235cc285816f0abe001a0a3d4e11a4253ac365413382fa10541d2814707861ac438b861b0265045e0ca81f0800f02342439373000e5342018c09d022e00c21dec579025a3e8a1d8cf6f032e0c421cec2150549051e0be94f6822f21f40a38117210a21f41ce4117822e42141d6d1971b9d045e0498117073b046c189c2d50051045e16a9197005200bc0ba81171e1d051e43e8147090e0c4c0149401101a4134345839d1b1a29ac2a58dec873b121c18980292802202c79d8053271e02b49ac8191056a0e74014852314d61acc17a439d9b360db628e85b286270c4c8a28d8c8627014c189434d82a2374a189c487228a30c4189880d10161e1479d80ad26b2064415a808b1b360d0e88f839721560a9a189d145140a374a0d6d08b082d051e0a381ad06260acc18fd1031c010c4e0a88e22835b440c01781ad02ee0cfc75d41ad805e02343028487056628b40a88751251a403c3af87570eb61a6c2cc86fb0a4a14ac29788371e764c8484991b721d2004c20f8cf9104e0b041618109025604c43cf4147828e06b401491971c3e373c3ec8a6b1cb906b68cb91451b9d051e40e8577232e3c3a018c031028e3794018809d028e1f2c014868b10fa06b4786802f02ea0cfc78841ad99ee123c956875d1ec219b4225860d0c4500c604e8147063e1f2c0d6802910fa0d0c0b9868b05b2029c291866b06560c4c6158c2f1b3602446e98f7b105620bc41a8f611e6e424c3ce88111b0e114c0c78031025a039c8b6810715ca07741288193032e0db4164434385b21244335832b03760af40618017066a03f426184bb0cc244b432f415b85b219ac195831308961244061815b002e008425d918101fa0d3218fc09d028e1f2c0d680290d1600bc0ba833f063e4ab43ae8f610f360b64248887d0cd6398490f84af066a0aec79643358656112c00f8017095a03f421d86610e4243f218fc1bb05b219ac956875b0ea600bc24880c300a204b484d806b07ee09a418b415b85b20cac24880c3003e005c21b843b01fa11942dc85a9202e056c1d885db062d06b602c82d919de124443e866b0c2e435c1e9821309ee0a2442d4147813a051c1a181ad1ba2440c18f802f1d72))) (q (ReplayFast.packedGroup 6 0x64c53680350882121c63f92e7096638720c9c21f006a110402c8dd10326373210fc02300b20af4161821f1c42122415594b08587110402c82c305561c6a161c03508823fa416142bd88ea008c2208059057a0b0e8d18f0884b309645a042bd812600d422093771fd2203415687592232058c3b794a50b8206940b88e70843f11049bb880d0e2a087a155c44109124cec328880b05da3142144c6bd0d7e192a140cd4f1c7240f46a6426380de21f409980d526a6061c13191de84ff415c69c426388ce006c20a8587040e080c81081b323aa4a9a099c06f0046001c43e827504c604ca13ac13300b2538413a8d211ae250246a542759a420b5400a4263831611f438a85890aa619b4a7241d783ae15b212fcd75023635ca0b5c2cf1a2a008432d4159860e4efa099c7cb1a420336055858b002902ce3ac808d901a28146bb4071a5c61d747b0917f283614e2037c0231ac100c624782c48047008c003803100e21444037847f09b60232037c0070062008c0748035088236f47059333196e32cc0379514811b03a476b8e0b011a3b62018c0710046001c06680310166037c4ff403180b200d4220936f205a12bc01892e6819b01640118ed9019a008c00380b3026504460b88110826711046de80291c1631cc1ea411190523b6a066c05900463b6403885850a2211f40118007088236f493194a0816711d4038c0231daa01c40ad800680e301c40118ed480e3008c0038035088201c40749333019901c60118059000e11040388a6d00621a5a038c0231b7a008c76a9403000d01be13181c4804702cc84280b300de11d4059800702b2008c0388dcf08820a442944071991e046c088402382b2001c22080231b9e3adc8f48feb025a05c4005875b23de1d4c849816b044e01c2011c441191e008ca80813282b302cc43e8312816701bc059815904a3160c2e541798c2210020acc159000e01bc059851108fe05e411f842f1c4108fe2468e2082f343bc23f8441090e00a470f9377184604b40e2880d101e3804148859500e61d4c830823f26ba058c198800b02d50566003806f016643bc05dc251005102ce0038441002a3634059806f000e373c336847d091200d413f40b3800e323c6c680070166323c05d81118fce374205dc0530912023c6478035088210746da859f1ebe1b7c05d87eb04da09d479d81fb222e4d6408883df058e1ed461787a08167001c6478d8d011b1814243844126ee204c41b91b710163cec61180530ca2009ca4c92c7222e04441bd82c305823d12037c06f210a0564059808d00de001c22080cf088208847118c4d1bd90566059808d00de001c2208159019e035402c844104420e0c72e4159800e02cc046815b000e01bc06a8053088205e406a8441044205641c18e408167023400380b31c3905e633582910e120c62059c0591e0e056418f408d811a001c0bc80b3088245c43f7880f0cb238d20c9c487019905e60038cc3011905662208158811b001c037808d032605e412f8f0682f338740bc8e7504a304b4013417982f2014c0478441083a0c920c9c17903260a4436641938882064c32e8e2e8327064c2208c2319e23474155408d811a1f1c783408d811a064e0bc8e1d03463ad20bcc489090e38ba046c44118463d7c71b8e2e80df01bc003808d2806323c02c8f06826700d422087e71b6a167c836408d9b9a001c01a84411ba615dca96406f811a01bc003887d0266500c783870f091e19b46738441059e34545388021042a030c2ea81bb037e48ac14382890dae4a048f74133800e3734099815b8882033a099c08d00de1c3c6e7408d800e110400a808d000e377c44c86b8819f05e4014408d800e110400a800700de0234059c4870d7102366c88ddd011a014c243844122ea2ea4057408d9b22014c0478db908821074349406f800e21f403780b3191e3744618811b011a00a2059cc8f1b9a029644c8035088210746e88c2b185e36349bb808f29664b9c40681a704c63f54951406f800e323c22080239ba2308c6da40078046001c6b0405d81663dd2003c0231d96033c037805d0c62001a037c00700ba008c0378dbd1db2121c86c843f093220343c9922480df001c01180a51b7a3b640378ea280bb0174067d243000d01760118e0b0046001c600805d014b519476b405d9b7a3a8c43e8a2d0eae3cec66a82b5197204ca003c023000e3b52011c0231ad2008c0038d712486001c0118d712996017204ec18b16b50176003802300ba35c2046c0cf050101761f48d75220634845178d548047008c8428023000e01747098ee921de00a41729511249501769218e1d228a00a43ec8a6b1cb5008e011805d013a001c0528ee921e600a42c182d9014e19043358eef0afa2ec40468e4f03763cb400f8185205d02362be89cf1996331c017808d02ce4464a6887570eb61d7422a8f370f3604b4073911d234a077412883db03260ff4164409d90fa001c011805d014a056c23b82d90cd64ecc195809c852712fc23b915d229229920adc2930e3a0b640dd82bd0752056a149c71d005200bc1438e5b22321d6c3ae90930f3604b40738109095e0b64248866b066a3c2c796857d24a1029602e8023000e21f419480a51c2600a41498489194d02967748e1305261d5c79d8ccd06e210fc05243719c2612249a8829380b23bac9618292814b) (q (ReplayFast.packedGroup 6 0x234a328eec811b0184a328023000e01846e1808d1d5216dca54408d84e6521c23a8e1280c3008c02c808d00c249f4776408d8046001c030832d24fa0232052c0c7253502362438ee9014a123c04640a5999a120424a840f0a0a147428c8eef1c9e3ef49da857729ae203437b904d02da14da030c0611206018402c8023000e02946e880591d720cb4308805919ee464415a844b049102960118007014a02cc8c38f3b1016121c4258dcc8167461c3b28759057e464488c88651d6a05bc34585770d7502960308023000e121c1968611014a310c6c68e0123220ab415a91f5087e0922052c0610b6a008c003847905d6123c8d5851d08961dbc21c8017014a00a4070818f017a156c509868b2aa5029603085b508f2112c21c801b002e184419681b10b0e04dc9fb909121660b6c09f8891055219ec57a408d9c2601be7fb886480c3008c6e180591dda121c1268ee8804f0ad49ea4023804e008c23f85e70149008e04680b300c201bc01180291a4200ec15886d11aed0236046806f05d64b2c05280b300c2009c2448023091a14442c2901f0316303c690803b0562091434f81c91aaa10ac3d387911f6a28ea037c06f004e02941a3802300c2029c03780a5016619ac13180d91a4201bc3f38d550566290a013c0231ae2018405d8027004600a43a3827e8177008c6b880bb004601842448d4b0aee4ed4406904d23ca033ea758d3881770c6c0304027804e02ec05980231ae2008c6908061091200ec3458ae28177008c6b881330166008c690856b1aed02ce01180ce814b008c0598d7480c3023401181eb004601bc43e80a50176018469440bb814a01bc01180b30a9d0296013802304c601bc0598d75005221f40468d291a4235cc01d8583081635dc6aa857d0b3e4b0c122875f02c63f8c9d494d0804f008c6b8802304c600a40468d211ae600ec0ba833f1aed008e0ac80bb0046056452a9307095e122404682eb0882161c052936f2596009c24c812910163cec88b8191031607fa052c02302b22954983844100a6023417580e9016605fc59c92c7056a0294259903f1d6902962208489006a1a7c59c8eb91e12068c052417f94aa4c1c2598f0682b305fc01182eb011a05640748441016608fc71080290a22069c0c98d8c834f4144a6241598166008c046815902fe162417580e9006a110411f8e210bf20bac0748d8d0d3e0ac499a9027095e1cfa0c9c47f085d05fe011808d05d603a470e808d00460bac0748035088212cca6e85771c450566046802305d603a470f40b382b207140c981a702fe02cc606807d23b235520c9c0b320ae087c0d3817f083a00a40c98d70843f0564059821f26de12bc0d386050992062423f817f20c2355210fc1a702b205fc0e2821f0352303403e93f51aa9087e0ac81c5034e18140bf80b3090e10742c38c0d1ae234e403e850b00ee3554424886303223e9c0c3851320c10716046815905d603a40e24159816605648ec81a702fe121c10f8d552a1212bc6bb926b1fb2361a10fc263005107160bf8d2882b302cc82b817f1ae205fc0d3841d032605fc131841d011a1904140880b02b1069e0bf80ce832712dc69c417f8166008c175808d02fe29140748193034e11fc7b9802305d60234074819318fe0d6a0d3cb39088200d424392e726ee203c3a981c50b2a31fc2598dfd237a38120c9c2eb01d231fc70f417f888200d424392e7095e0bac0748c7f02fe2ce40c9818908fe4b5c2828517083a069c04890611bcd064e82b8c7f0882107470e837f1bd905fe25782eb085212cc9b7864e80af0afc0478487083a4ddc1c781a71ab2204c0008057106e52cc9738fa70b36165c9e084a1227d02ce0bf80b31a42064c014417f81660234220802318fe4ddc175880d01d21d646c68feb03ed02ce0468133016605fc69085230386121c01d821f019e0ac430293ab15c6403c3af8757106e3cec7d3833924c1087e04681eb85d603a4694417f85d603a42208c7f26ee20343ac821f1b1a05fc63f803508820bac07484870d3e506462481eb1c0d087e2209377101a1d6463f82eb01d2363463f803508820bac074848722321a7ca2740b3a9d602ca067c08d1ae502ce04681330166121c6b98d711a42221469c40b385d603a42208c7f1c3e363415892be811b01640678d75011a17fc0594193904235da059c08d019e304c02c861d065a064c4ff80b30c6e19b42e780de8327033c69c8d21016600a40b382328167420c046c0cf016609fc06781931a5235c40598481011e0164a70850b02da0f1c04640b3819e064c6b88d21016634e410f802902ea08ce4148d76843f033c30e832d00b209d40124193819e35c402c94e103261204536802904fe05cc048850b078e0e8a0c9c0cf1ae20164a708d21007602cc69c8bfd175a00a2059c0cf1a4235c405992e482b71bdca6b40258b820092067c0590882008c10f80cf02b600a4155819323b208cc75c87f5025a09cc9d241938556064c06742ab8046087c06780591ba231fc23a8d8c82b7056c02c818923c6064c75c82730c3a1944816824e832700d42208487038a4b9c2ca84af0e85056e02c8dd1090e07142ca94a8819f008c0c982ab088201640ad80cf1e11056e24381c50b2a29bc2209377101e1d4c014815b273e3ad2155c19314da0aac22080591c421a5478442ab8046) (ReplayFast.packedGroup 6 0x25c04e8dcd01b602ec2c38dd30fb61bfc53c83fb1b6a0abc51f40bb8046001c6c6848900a6369c86a94011b36203c32b875327f636d204bc08d0046001c03080971c263ba4029848901760ad481f8ea9055e09cc77786ff0aee4ed4406880f209a3f541298753229e08b422e81010a6d02ee244802326b23cec40585de812f008c00380610096112ca3480651e5652f42ca8c4319ce327424482af161233fa046c063012e02746188c2d1b9a02343c685870362112c246934521621a8c0108b870de502ce52387a7230102360308023000e018c046809d1b4e1a2c6e986ff07fe02cc6da827305fe1ee47fa8fd5102619f48a740b3948e12bc0b9812d2a4d025e62c8023000e01843e68183061a3ba434590411d5202ec157827305fe1ee47fa8fd51026126c22b914f1ddd023615790411b69018e011800700c20ac401780970ebe3f8c049809d011a018c23b93b3097e16548fc949280c7008c003806300c20ac401780970eae3cec30e813b15e63c448c38e22811b008c0038061056200bc04b875f1fc6024c04e844b255e00bc031808d0f9a008c0038061056202cc3b88e1c8167008c0038061056215e48aa87511c4502362c38093013a1234011800705d6018c06d8061056200bc04b875b0ea61d5c79d875f1fea06d40598ce71c3a4d1430b805326b2155c04682b503223ad40268a47202a185425d84c31f2654fa059c0930046001c17580db00c20ac401780970eb61d4c3ab8f3b0ebe3fd45798e2300a64d6404682b5207e3aea031c023000e0184158802f012e1d7c41b8fe301260274175844b00c6085c02685bd0ae2436421c8465017e03f4070858723061c64099860523f64c6405984870c8a1a6c15c81368267024c04e80630896008c00390d9017e0184017817f1e1103f62578023000e0184158802f012e1d7c7fa80fd299e06c42c38807056a13648c982fa81fb123c011800700c20ac401780970eb220343ad90930f9a03f49df80b30d160ad4060812d0376480c72d40fda97e3c2205fc093013a018c026844b0b7a10e42328571098612ec86c802f0046001c17580610f4e02fc07090690f1a06d434740bf80c61e9c049809d009a112c2de843908ce119486c85710046001c03082b1005e025c3af8ff5036a03f45798ce723021e343e680bf295d03f6011800700c200bc0da848f19fe3c2c0999180817f34c40a7848f01260bac15a8cf3017e4d1c0dd81bf245600840c78e3d048e2ae428f406381260274011800700c20ac401780970ebe3fd40ac80630f9a03f475c940d07fe3c4207ec0930046001c1758061013a056403187cd08960ac401780970ebe3fd47f192af034e0ad46798191077a3c2c75a83ff2819018e22591150ebe3f8c0d192af0f1a06c42c39091005e069c15a93f7002e018c0da915d01fa119440d92a6836b338c5798cfa81fb008400b844b01fa1a8c2d4910c834f00bc8c88eb515e63aea0d1c44b1d72464415a93f7002e068c784847722cd068e017817f95e63c420acc48f00c2008c00391150eb220343ad87530ebe20dc7f182b1013a187417584870c0a4afc36993bf087e16542ba920701660ad40ac80e100521a2c05f8eb500a24fea0acc641091e06c49fb8017087210ec3c3953f09ae1c6432285c90cde17da059d19102b10236139940d07ee023204ec023000e01840598ccb198e370c88a87571e760274709863b19aa3bb415a903e813b018401180071b8644543ae879b0ebe3fd4158802f0166085c175848f02fe3bb43d3809d087e068c07080291dde15f41ff94af05fe0ad403481db0181068e0a78ccd199206c47778af31dd251c43d9409da22a1d6440682b1199a33248fa849d0f76218426386f7013a1a2c3488ee8813b0ac48fa88610dee44543ac880d093a15d43dd802f1dde2bcc04e8ee882ff44543ac880d0ebe20dc7f182b1090e1814369815926324efc15c869b026e19143958eee82b30ac436991150ebe3f8c98c869b106e3fd40da82f904de04de2a893c08167008c003806105d6219c6e18ea9222a09cc3af87570eb63fd479d8753281a0fdc05d80290166036c0468e1281770ffc77740b3a22a1d7c7fa940d07ee1d6c3a99191056a09cc01793f700a208b4094858715ea3bbc579818b1dd10236019848900a6445c52f875080c301846b98061004635a493e8061004635a404689031aa9023603080231ad20234a328d70811b01840118d2100b2001ca0c8759101a538429e40618046018477580b324860232059c0b300c2008c0468c011dd502ce0308023000e373c75b808d1dd633bc19682232321023601180611dd602340598f0d065a0cba059c02300c23bac059808d017504ce390878d00520ef40c89264817716f478687a7009a33bc19680bb087e48843c891808177373c78680bb049e195c808876f187d02ee8208f0c8167018401180071b9e4fac815875d0f363adc0468f0d1e0e3bac17580b3087e02ec12782e3026600a434582bb19e504ce171934519de0cb42c393f70f1a008403186a3170e4a9a05dcdcf0d8e3c3a059c0610046001c6e793eb20561d6c3a98eb7011a3c3417591b1200201441e8824e811b008c00380611dd60234025847b19de0cb4175915d0d123db417a80df0172103a046cf071b9e121c9e485771e1d0186046825100c1023603080590046))))) (q (q (q (ReplayFast.packedGroup 6 0x1647e38f070202373c2448060813b415c72e4073800e02f408780a7013a024c06e80f70912060c000804700e602fc158808319ce113407f8eb50cae048c51181951cb503fe07b8073013a122400380bd021e029c04980dd017e020c15880390ee102fe00380bd1daa02fc1f28ea2817f05d405e86a0813b03dc2448007017a043c0c180ff024a148c2bc849b101a11348a98f2b095e165482b809d0d6602fa04ec0f70e8e15e429180bd20ae3f8404e816320f9049600380bd021e060c000848d08f6011c9b3842f19ce0dba07fc0f70912001c05e8001008e36f422688590fbe5004406904d1faa195c0b98db5055e03fc37f8dd2820303dc000848d000e02f423d810f0306185c213842f1fae1acc1b740fd9f8e3b5207bc007017a03d6087802881a3001c00080591f8e3c1a05ec00121ae084c010808d000e1edc023844f053a19ac6fb9482811b0e84a6040739f8e001a000c0071f8e000201ec1851129000601e8f09007a00040468ce708f2001c9b0848f00e5023601e8001011a001c6739361089e542a046c007000237c401e87671daa3c1c6e68007021e00a400380472aa60ac40038ae72976428475a40738cca13c201ec007233200f400380011be2043c34580291db23c3404180731ba1020e158802280e7031423d805b008e113c83a80850106443c27485e914e900f6000803d090e001c6f88061800e043c365403d8002001c023803d00c219cc0924061800e50940038df1021e1a2c0149361186230bc6e78db5277e203440587850c9a366c2d1808c807b01840008007284a001c2278df1021e1a2c014936100b636f46188dcf277e0abca5d880d102620542ca904d00e63fd43ce9075278e118423284af243e366c1eb83a5202604a40b9803d02123ee40ea40bba3323c1a000c0bb0002001c67380d10f6e04d205dc0011c3a3c240039199000233846728f0701763b5405e84591b9902f66738183000e11ec05e8eb5089a02fe3c885b0817b338400382af070d02ee0148007248e37347f58759101a05247854061a332001a004c17d01e9000600391990002001c01490f501a1000603080011db2388478684890e8e397c82b94811ba100060308579000e002476b8e1f277e0afc406881310161d640398ff51e7649847a880510002002c9558dcf02e611348a984af021204a40e5901304d20bf2004c0610af2002405d8e0b08f6001ca0990750b7e380205dc579277e121c2c6847b000e504c83a859529763f840c0809d8c020abc7204009890e01840048e0b29023632004c1c300c203742bc93bf1016181424380090af2027400340098af24efc4068759090e0024a3f92c327d63a8a004cdbd185636d415781510011027622785bd2442529c1ee910b09b2014423084e9116e4c5a030c061000e388485f92471ba101860309247000d02462088ec880c3121c2bc849b101a1d6488180611c3e36349618e0080c3440c243857900c24f246da40618e8e121c2bc849b10163cec03081c30306001c0238c311b36024415a82cb059a4cf49ac819100a2049a048c3a51862070c0c18007008e01d4153406389e60e9c20b8213295a0f12030c03917f9008ea118759101a15e424d845508ae001c023942302ea4c72003c02300c635a403180bb013a001c6b88477090a17c2003c0630abe018c04880bb091234a404e8007036205dc42880be800f018c0118007012202ec2448d29090a115403082b101260bac0708d47284605d43ab80bf1e6e005c6a080bd242e34e205fc0bb08ae115401180070122018415885308177027403180bb299635c205dc0630abe4f24048409d813a008c003809100c20ac40318c0d182235d4694863b1fc9027604e84870175027604e809100c602ec05f80f702c605dc9c98d7081ef01840488023000e0ac490c860501321d7c7f186290d361d5c3d5843f00c6304460692071ae203dc37d8421083e209c3fc8444817f02742ba8023000e024403082b100c61a2c6b884770a2212fc037904f005a058c21b843f0f5502ee0318d74813b018ca708023000e0184372809180c634840488063012f304c60794bc8123018c04892431ae10246031855f00c635d4a708c1100c2126c406880b0f0a1a2482b8d471a7205a4046c4870c0a024479c8311032e4482037c4bf08ee123c28885832926413c96c86f702c6180c802406380c6008c0038061011a025c037809d1b1a3744029918710ca18141c78765087e3f5490387db1ba501be04b808d0046001c030806f0176476443d82af1d5101be04b808d0046001c05d8e131dd201bc77640bb812e1a24011800705d6037c7b6409780c6123c04b809d186230b405d8dcd08ee103c14940bb80c602340118007012e374403080bb1b6a0abc1a640bb80c6025c6168c31013a123c02685bd017606c403a878709a2117a05dcc2d1862008c00382eb01c234c410783730d0a503a04bc48f0046025c288847f205a060c05d8ccd211a103c7da95088177490c04bc08d0046001c03080971dd23bb405d8ea9055e0b8205dc0bb018e544a05dc48700c218140118ccb198e1f3434590571c9e02440af4097891e012c23d844b28d23cac2ca81d1011a008c00380610306103c8ae8cf719ce327434583e0811b0234288848d012e425c04e40978bd602360318023000e0bac030861d011a) (ReplayFast.packedGroup 6 0x4d9c2968f070daa397202ac00d1b9d013e014800721ea0034003810f1cfd00f60008eeb001b03c403e800d009e2be43ae879b00aa024c1758a3d000e2cc401e807f1c02505409481711c460ffc2be81dc81e3003403e804f000e2cc401e80f11c1603dc3f38e2081ef05c44148e2281e3003403e804f000e2cc401e8e0100ff167c71192c30eb220343af8fe32752361a03ec00d009e00a402ac001000e02ac02a404f807a0034027807d00fe03c400382eb021e0004666805b030602b40808eec815b02b47f540f180fe0004006804f007a01f4003805b05623aa4a0c875f0eba3fd43cd848f02e2095c77740ad8eb2203400081491ddd01fe078804e80fb0004709404f807a0004003807f1c2500f60068489007a0ac403e804f00762be4571869f0ebe1d5c7fa8f3b01e251fc368805f087e15d40038045014e024c175810f01ba060c24480f7052e3cfc02880ad26b24a540c882b5202a424432983ab1cc103de21f803b000e0114053809305d6043c06e8183091204ec67b8511052e3cfc9ec865300a202b494a81912426397a078c00701a30bac07a407d801a00f41588489009e00ec571800705d6043c01486d10d162be43ad87ef0ebe3f8c75d8cf919fa167ca7a926b0d52181c30484b1096a51b202fc2bf24c2073c17d404f801a00dc01e800d000e0bac08782b1000200a43688eee807b003401e804f000e0a5c0538093021e03740008ecb1cf232e4022887d0f22416480886b50b2a16ac0b8917f0d1e12bc13b84ac809f00f443e800d009e02ac014803b10fa1224049805f0afa1b8202fc007195616ec2ca820f051e01140008cff16fa523c3a690ed04fa4754a41404f801a00046668007008a12240538cab041e16ec2d580d100522df43c8948f21da1a3c015803702e203c407980ef29a207041b485750caa475201ec007001a122401e810f1cf23a8c7b492c2807b21f400680d1005200f401d848917fa013c75a82b30ee1013e0688029007a00ec027949d05661d442be8f11017a001a027c007017a3ae40b888291d7500f624480011d52329c961400d800e0034027810f0306017c20e80e9007a03dc03e80fb0246310c09982dd1c4104ce003810f005212dc82b8dec8247001c08780290912500440687ed052e223c6c240fb81d203ec700859f055e048c22b9142824738041578b091c4503ee003810f005212243a39401101a1fb4a4b938c80fb001c087802901ee03a40c18e1d19ce122403e80fb0936202c79d866724c2065482b8e5a81f7001c087955480fb12246708eb5055e01f47848f0b1b0e2034409880b1faa1e147fa8f3b29ea52bc22e82b520ae429c72d8133072e06540a940f781d2001c08790570ef100f6003804f021e00a4006805f01d200042418a3d1b9a36f418094011b1a202c3ef8f3b084e00f46e8877d01d5017e003810f0306000401481231b8633347c6800110ba384a027c00705d637c443e80f70086034c09a828f1ee611842328137282a03ac09c8141003e008402f852d047a0d9c0278315023e03eca20953e826f010c9a9413581ee001c0698043053a11440008bf905d621f47c58f4b291d04ce24492951cb5049e2598154824b00043a38e4e8247000477440f7801a03440308dcd005212cc0b980f7101a413407fd25d1ba503de0038df10602540c01440d1a1ea001a011c6790d06171c94f400d8a220034246819301ee008c0688061147a00340c18c31000e01142888583052e11441f640f781ae008c0688061147a03dc2c18dd30afa28fa07bc0d11b6a0abc6de40d7804600a2068c00d0046001c0c180bd88a219ac24685110b06407c7b282370ba6174439087251f6a48dc27d400d80ae0032041c0011dd9015e1e78006801b001c041800d004600040148dd11b7a370c6158c2f01d228f46c68057057e10fc79f805126b23cec40588008107003401ec0011ba236f46da8dc3185603a403e8d8c801b001c9c48dd1001a001c6f888990c0a001c6f88023005201846c68583007e374c6c3857d101a202c40a8fd50fda3cec3ce803d0c4218947be8430807b058c0c28d9b032a4a540ea8051282d00366e88605000e37c444c8023000200a46e18c2b185e36346da859f0082020c2338dd31b0e203440588150f4a1fb479d879d24d6066401e8d9b252a065400680b1032a15f4003806702ca20c40ea82f1020608c2041c0011b8636d42cf80230052374c6c3880d1faa1fb431285e524d501ce069847f1ee501860008dc28047001c000805501ae001c00090db00a9000605e800100460184003810f030601646778e1f00b6548440280070002016403080bd00e6008c70f805b1dae043c0418029091a4fac3e08f0e81070344011c007017a043c0c18001005201cc011808301ee016c2628ce701fe3ad4080d521100903fe00380f7017a043c0c1800100e600a4011808305621314248805b28321d7c3ae8ff50f3605c4aa980fd8f7e3c2a07bc073000e02f408780290046020c03080bf9f8e3872011c0bd00e6001c087802900c2000470580bf0f2a008a05fc0bd01fa001a039c007000201cc96f8007017a043c039806103060ccc0004073800e02f408780291f8e37342bc80611b1a060c000805b2a42113c6189529285606440de8d9b219605a428590130252075471f879680c3001c05e80730002)) (q (ReplayFast.packedGroup 6 0x1204a6b41b78a3206da1bdc44b0d450bce24782f2869b12cc305431b88461c5a18ac3150636095c33f82488293053c0a4834d0cfe0ae21bac2b9015608f21b9c0e301ce1d2c0cc40338066014c139876286e3492c0cc436f832a06620bcc51d02f100768eb83ab00390006000839886cf0004635435b8002319a1a6c00118290d1e0008c16867f00045fb433980023c6219ac00118350cce0008c6c865f0004685432b8002341a194c00118650c960008dd8863f00046eb431b8002341218ac0011a010c4e0008cdc8623000466d430d80023a62183c0011a190c060008cd885fb000464242f580023222178c0011a2d0b960008d2285c300046d442d580023672164c0011bb50b1e0008d18858b000468842c38002322a15ec001188d0aee0008580857300046bd42ab80023afa143c0011e010a060008e9684ff000476f427d8002111a13bc001088509d6000844884df0004766426380023b8212bc0011db9094e0008cbe84a3000465d424f80023302126c0011ba909260008f12848b0004681423f80023c5a11ec0011ad508de0008ef284670004773423180023bc2111c0011ded087e0008e8283ff000470a41f58002333a0f9c00119a107b60008ef483d700046be41dd80023c520edc0011cf507560008e9a83a3000474a41cf800239420e5c0011bdd07260008e64838b000473341c18002390a0dac0011cc5069e0008e688347000469d4199800239620cbc0011c95064e0008f02830700046b7417f80023aca0bec0011b95059e0008efe82bf0004769415b8002337a0acc0011e0905560008d7882a700046bf4151800235220a7c0011ac505260008c1882870004755413b80023a9209bc0011d8504d60008d5682670004739412580023af2091c0011b6d04460008ec08203000465040fb8002329207bc0011b8903d60008dbe81e3000461a40d7800238a2068c0011bf502b60008e02813b000471240838002311203fc0011c3501f60008d2a80c300046c740578002389a01ec0011c5500a60008e0c801b0e5c15a8234800f00040878e7a8003001c06b8057000215e40a14001807a000400680591e11001e00380290002003402c886b1ba1015e000800d00b2020a01ec00d0c3a0cb402c85cf0053000401e800d0c3a093a000c02900ae00ec000848700fa2ff40038061001a45e475a955315cd015e03e80ad0051000600380571be201f40148111000101f600380571be203d2000c00700c2015c6f8810f0052000473b81f31d9d018602b84750019015e02b8029090e00f406b806100762ff470e40618052035c02b800d000e45e401e80011c2e37fc0ba80390e25015e006800722f2035c02b8029090e00f4700905115cd015e0068611007a382c336942e8053001c006805700c221ac01e8e1d090e001c0069245021e00a4a00880d0fda41343458001007a384c24081730139018600383cf00af001c01e805705d6043c0148d8d0002370c03e8dcd0d164efc406904d001a05cc8f294fb1b3614140dd8bba80af001c030805680fb003430e832d00b2173c02b40619be236f202fc3971805015e6c6803d801a001c8bc803c809f178417e403d80ae013c01e80d70912003402c805f0126210c2bc8f0880bf015c02780d7001a01640038dd11e12010c3a381f51cbd015e027803d01ae1224006805900ae024c421857d1e21015e027800d00b2160c2e58dd0809f017c02b803d01ae12240008061009e03c475440618912000476593dd1da9017e030805f00ae035c244800d000e01f402184810ac63fb40b1807f09362034405904d0fda3cec93081951cb6027689884b30b2a056c29d407f80ae035c2bc955280fb015c01e80d7014e003402c8dcd004a1f7a030c0d7007a015c00680071b7a158c300405f80ae035c0308007008600340008ee903ea049202bc03d01ae015c02f807d009e044203ec057013a017e02b803d01ae000403e804f1d95015e00383cf01ae015c15f803d014e070c06e800d00b2160ca808dd314961cbc1ff8a570dc60d44a564057807a015c6de404f8a025064156875f0eae3fd479d805e807b035c244800d00b2013c01e80d100762ff403f8f0881a300f4003800d248a01646e8403d809e035c244807f01a2010401e8bfd000e003492281c30c3a0cb4673866d1e1620a40b18375050d00f606b807f000e00349228dcd0fbe147424480d72802202c79d8007001a49143ef800d007a2eea068c07f009e035c24480d101e300ec5fe8eb481a3001c00692451b69027606b800d1d7620a40b385ff1c8101fe7a1800c809f035c027807d0072122437080010afa3bba03ec0011d51013e003800d248a018201ec19103da4cf2006c007001a00f45988e1f00fe1224006803d00fa00ec5fe8f07091201f4003804f05d6043c01e807f012628f401d800d065a144404e8045052e33bc2c180eb0ca601447f5817123fa1d5c0c88f3b108a152204ec07d007a01fc01d800d009e4fac3688f0e80ff01fc003803d1662003470f407f807a01f40068dcf00ae3c1c36a809c80fb001c068804e80ab06548fe404f801a3b5c02a804f000e00f4598800d1c3e05c4049800100fa120c78386d51cba3c3c41484271e1901f6003803d001a05c41968f0f105202f47864055801a3b5c0278007007a2cc40068e1f007a003400380550086) (q (ReplayFast.packedGroup 6 0x29c0988067019a06740298037159a02f4085825104a6085c184819e827b06742458131034205dc974931f0eae064479d8f3721d20ad409e8235072e447c04581ce827b068409891dd0b2a4ba43ad841d033a122c3ab8f3b21d20ad48c38f3702ee4c7c0c8803500a600dc047815f0b0e19b411a8611027a527c0cc920b2a7d06868418166833f1d24971419d806a064a0c4c83f0249002609892e900a600dc5668a2d012a21f40b181af28ce0c5420a832b024a3244004804d041e4fd41658337023d008e01181ec827b039c88f90770e81018e8528611097604f403191810b5a301410a81c680c71844261870b09e6018c1098a35067904f63088479235a105c1154131830643d408741059be2097a064cdf1030502ce12b81d1049a0924888875b212607743028171056221bc2ca80e90462011c01b81b5240612bc895408d8336063a032c0c9260900d602c828700ca008c0988189012600d40d082b1056604ec07d808c806b02cc098818900ca00dc01181d7027a10a4082875f0eae1d6c7f18ff51e6e1d4c0c1819d033e05fc0b78f3900a60c4c0af815922da46c4139803504ee01ac17f82b706ee1fda0cfc0230262161c175866b10fa151c046c2d1011902ce09e8198811b4d1430b8587011a13941c192a706f50196011813103ae029c0268587091a112c52385bd087211948108065033e206c05982470e4215a426c84d70bfa174c44881ab06d1075e08787b7053106260c4817d0046012c098810f014e01940e9c15b29790626011868d0262161c3358547297a05f209ed4eb026100d615880350e0d04c63e68059050e04c409e819d03a6057a09ec0230312008c09e815b062252f209ec1d70262016409e831f01ea0b540ca81d983b20b220ebc023077605f20c4c2c3190e062209ec023027a09341958245297904c63e6813128d6067408b8198833b008c246862702cd04c601182eb10fa04c41618189a97a0b82098d46b0262008c92382eb10fa008c0c187d9066652f2098d46b02620b540ca8059063e45b479b882b1ef60b22098c02305d621f4098813d891a189c0114131849a0caca5e412b8dde4572055c14f01560ae207fd30903ed03ce41c82ba817b042c423813a815705440aa915502a5027e2f4932e804701641198023050d00d622b914e8047008c04f80bd0156070c01a806706020c4c0af93ab0eba3d840798167096647748d18177052206242cd859705ad03ce01a80ab02be4eac3ab8f371e761d7c7fa875b05620c4c180841d00a6023c1b9874129d603cc0d7819910ee3d648e691372866165c0958131033a082a079c43f06e602ac0af93ab0eb6424c3ab8f371e760ac42c394eb035e0664a19819101e610ac10040f386e60c440ad92c1021205fc09486da817b008c04f803500a602f43e6815f025a3fac3ab875b1e763cdc3a9920500d60664139865702fd02f602987cd1fd61d5c79d8f37240a0b4a04fc0ff004602f401a805300ce05f404f84b301e645c43f587f11e6e1dd47b090570332039c285816d223e14e408683970dee0cc40c383ca81e70c442598587091a107404780a7087e0a4482b819901ce142c0b6853904ca04f4426882b105e16540bf83311e763cdc39e909300921e9ca19820902120644121812903ae0a1426880f310a9027e0ad8311013e059a05ec06702fa078425987cd02be04b48838173017a352a0f0c48d0bf2059a07fc0ff00460c740be82eb10fa0884259866b0b0e151c0f0819902b205fc285816d0dfe04f218ec4b30f9a492c169d46b03310a4637f8d4a81ff03fc0b341e18b0e0354335848d05223dcc8a394b506320784232946305a50b5e29d853905761424283880283130ac412e40bd8af60c82011c0230305027e2c3847f0312184c1eb40238466008c04f8287017a043c3e680bd02be059c0e9d15502b102f614380ab017a07440bb84b3191a0f3205ecfeb0eba3d840b8816702b212cc92e409f804602f4143810f0f9a024c0878a3d1fd605c43af875d1fea1e6c0af831102b60ac4288858302b211441ff94af05fe0ad41348089276e04a404f81d317a648da011c02302fa03fc143810f007e0b5c18e813303a2167c25991310fd61fc479b87751ec2415c71c839923c90c7616b816702fe167c09383bc85bb167c09342d782b60c4416e418581ce05949ba40ff8bd605f2048c185074a2e2a011c0bd0fce03fc069804305d621f4335829d08a234f40118f8b05ae024418e40ff863e048c126859f22621fc47b084b321ea0b840b980fe87bf44c43f88f610966049c92e81a6813f174c04f40bd85d621f405e43dda1da520a116c2ad07c608b21edc025035d0eae05383aa87af11fc20d43c385660f0a1eac40303b50f46849920283b305a47bd882d03b10c861ff86ff2a4d0bf692e8eda85eb0b840ed82f505fa1164140428981ba283a0e3d3912851041e0b88037057e122c1589111159a071c3ad800b0512424c083832108b10ef682b8198838f218c43488370eb21ef497881c701310ec60b4817505a90eb60e0866305a90dbe1b79260875701342e183b287530afc201870687470ad40c8836c874343a4383876505661d649568124873701dc3b2929486eb0dd4172439982da10120aec6c902b908be01c822e872b142c97c438f88d219321c3c50b10490e0e10991d486ff) (ReplayFast.packedGroup 6 0x2c2011c033046600447f5875f1fc61d6c011828700aa002c8498171006e029c035859b00da00540af406d885609f4084810d0ff204bca23406b80223fac3af8fe300460a1c20e8761040a47743ad87ef069600dc21884b10016122c3ab8f3b1e6e05c413e87f70fa647dc36e806b01520f640a5850e80d702c40ca850e80473fac24587571e7605c4057803723fa0644080802280ab181454940238022122c02a803702e247f40c88feb0eae3cec05782b50ebe3f8c3b0841d10fa00d40e481a3032e081428286050666008c54981c080470a742288045041e3e0c82e8b7d291e11b41f7858f264900460088035001201ac3ab8f3b004604b4186918703b5008e019801100d61d5c79d80230eb61d4c0298067006e01b4085805300d61d5c79d80351ea2064a011c023230e09ba035c011001240ac7f583d48023004401980230012087c096848b0126029c03380d9006e01c411b866d00d64ba478d823080d7014c3ab875b1e761d4c874927700d501c60088033004601c40a18009043e014c2458055039e05c4159931f07461c1a038c0110066002410f80530046122c02a81cf1fd61d5c79d90e9056a545a008c009006a00440458281061a122c3368f1b03a205dc259931f00e20644282850b177638e2045c0531fd61d5c79d8f37240a004405380090126019c06c8035011602f424590e9222e0ad40c8836d03923e140bf40bd867221cc088408b825a014c01b8feb0eb61d4c03582690eae3cec79b9205212605c400880a7002a0bac004809300ce036401a826d011602f42458339038a17fc8ee81dc817b43a488b82b503220c641b6866d0391022e21581150005004620e8053001200dc047808b056628b4960859f0ebe1d5c3ad87a90ea6424c05e8171025a01ac008821a817b0acc01a86d30619022e00487cd006a064c0298feb0eae3cec79b9205091643a415a817f2a2e0662019c033011646640c1405582e200dc02a4033806a002401b8053017a033407d8171025a00cc088826304e608b2019c009011602f407d8035014e00cca328257022e00940cb40338012022c05e80fb025a03340298f5100661d943ac92e928ca049207dc035061a076c24583a8819b02f40458035075502f68cb808b850e06740458037017a033497487571e7603ec0a4918702bd03ee004809325d21d5c79d8523031e122c0bb80fb2206041c15a83a10305041e1d282eb10fa0db49de82a30322119c30d801b222e0cd48ae40fb82a24c7c1d190e8819b02f40458035001203343db80fb058601d207dc48b02ee00dc7f587571e7603ec8fe8107015d03ee3ad90930ebe3f8c3b0829d0f6e112c3028177006a00dc028800b001e404c1028129021212bc2938fdf01f2165431582b301f601d2083c1910a460024049818f02030ad41b640cd80ce022c004809305ea057c97487571e761d7c7fa82bf24c24554158810710da0bea05ec44b0c0a022c0bb84290012024c05380bd00ce033406e82f525d2283444e939b0ec209d410287f70a121f4c1cf8a09074a065c1b3835b08b1033601a87b7220601d407d822f058d01d6023844b00ea0334072c2cd291103361c1829d1f160f74a4186d7004207bc18582a4817b122c04581770a46002401b8093014e0364974889d0eae1d841028f3b0a1602f404980a7220609041598133026a070414683a0817b122c0a49187263e065c1d28d348117022c0b3803500123f1c9d98c010b2a02f40f581510e1a04d205ec477089612fc21b8019276616e42d485950012300401a803700a602f40888133020203ec245817123fa06440ca82932926207c0e040bd88ee12fc21b8019056628b43af8fe30f52528c05e80cd0c0a32b431540cd806a0b1484340bd806a0cfc183863b10f9022e12484bf08ee0cbc196844b276610dc2d48019210d002605e8009019a0bac8cb887d065e022c12484770b121d52045c0cd001202f48cb8131033a0cbc175887d091605dc974931f0eae064479d8f3721d20ad404583430391033600480bd089606740988053027a03347a887650eb24ba40728903031104f6004819d091604c409e914104fd04f6098819d042e02f4225803500a6029c7df83db027a3d441569194827b093c03140e58556436412440cd84fe240c09d400982620674245861d017a00243ab8f3b21d20ad43af8fe3006e014c566887d0c0a112c06680e5045e0acc840928d0dee1654575832b2266130c25d81ac81cb067424581310c3a02f400487571e7643a415a844b02fe01342de837d1f05033606682b3033a122c098861d017a00243ab8f3b222e064487482b51e6e00dc0298acd011603940cb819f02764ffc88f40e5817a440c09b40cd817a0674098848b0c3a00243ab8f3b21d20ad488b819103160b043ad90930ea600dc0298acd038604f41a087e30fc21f943d7883d05e2023c02982b50322022c0668f37064607ec1ad845b2239033602981c3011e03341bb834501ca01ac13c82bb0436161c4a1418b811606ba09ec19d0c3a02f401b813d0316067e40b831483171054568818b047d04f60ce848b0262187405e80090eae3cec88b819121d20ad404581a70c3a067405e80090ec200dc0988053159a142c102815f082a24ea066c407267e44ba05ec13d046602f4053813100ce03340ce848b04fe162c15f8c4a817b)))) (q (q (ReplayFast.packedGroup 6 0x46407780870b8a10fc00a81fe80eb01d4004807300c21d7c9614075801201cc030807503fe167c15982bd01063f8c045835306be0d8c14e83dd0036435c8fd80d68117002404d808f00ea07fc0398061011205c464684af0c3a120c233808b057a020c04b85832169026e004808f08ce0af404181410272025e1c180e506d1023e004807300c201d40ff859f056609ec004807300c20acc03a81ff013a3f8c2cf800923f6179c06b4075801202fc00482bd010601d4004807300c20acc01c808902ea026c3ae8f6128d6072c7bd803c811700240398061087e005422681fe810300242ca859f1e5607fa039c00900e602b492280570086022492393670a5a07fc04e82dd039501ce00480d300860a3ca4a8073250607fc04e8163010210fc381956e81030024941816300e60274069949503fe02240c08063039645c401f81270fe216540404089801243d4068402380460772038c16b210a01c40be81f1033101c668a8021059e3e3a02ec3ff059100ee08d8192803f00240aa807d00e208f400f80e905724214172848306ea00ec0a8810502ea0f0c321809b0a0a1d747b090af02a5007e00f80cf0012007c03e8a6d00e208f40aa82e500a705b401f84b325d209c43ab875b04321d7200fc00900fa123c0aa8071047a0544064801f034602242408665024e1654073850b029e05cc01f84b3066a0d1c24a805d06fe146409a86f70e2214e4426805302a620cc1148227056a0ffc7fa82f68113039c0a88173007e12cc17292e904e207c43ad81cd0ee5007e004807d019206ec28e8089003e0e940b04089801201f428e848f1a8212540704071801201f403880c9029e07ac0aa807705ca022415c8605056209540a94089801201f4064807705ca00dc0aa8177029e123c48191ab026a147433181a30eae1d6c3ae8f3721263d847df84af080a4a8203bc009009611ec03e848f066a0d1ca7e4071801201f40aa809700e201dc0d1850b05ca016415c814f056202ac0d8887f072e4d2203bc00905ca016403e851d044a02aa038c00900fa0b64038865b0042435a038c00902aa025c172807d21e605440ba805905720f0c0d187e702a604d44208f7a80c7002425981fe80ab05cc0b281b4806b2abc3948aac80670ac401940238046095c00481551be20272011c2eb02aa008c30e8605006a018c02280551662043c11881d1284a09340b890a110dd018e30e82eb0c82018c02a82450656043c092824d03a250643af875b1fc6424c8fd859502e201c4134828b053e4f5415a838480e3093408781d1166208c40b8804708a210ec257910b08c200e4195824500b6021c0948139028213bc08490b30bfa02cc07180c30226434a031c0090c3a02740628b311eda08c2011c009013a055405d8035049208c403880c5049a4d6c3af8ff500ee031412682eb021e07449ad875f1fea008c03182fa80470cac12282b500b6522c5388023235901de175810f03a209a403182fe80e3114402d80eb024a01c4134805b10d609347b582b527bd01c61958245276e022409c81410c2242cc152405f8322017a035c02103f900d601a815505d6043c0e8806387fe08fa02ac009013900d60048155013a00d4027c2eb01d2092411882b1284a093201ac05b05d600d415682450656043c09281d10f222df4538820f008a3e147f5940f00560ad43af80ef1fea16bc027403590d60932004c00902ce01c401a8049a48608ca01ac19d009200d48ec9509095e0d640bf404982be01c402490ef27121f340c1950920ae12bc1b8403580e20a1c01a80498012059a01ac481006a029c7a1818d0c223fb40518a7b0036037c152939105d20d942c490a509022b6a009c0dd021e036a007c51b0dda1002005c063086d002603880490f9a06741de80090016003c24580130017142c302848b07360814005878b21c1004e009916880a7422c1ce868e80130a1c0ce807120ae014c00481990a1606548a587890ed249840af92450305014e029800980121f32029c07120ae014c24593270331000e0e784b308a2315c14b85b70662428c91c800280a315ec6a5400d89e211340238b19238611e42f190cd001a1392004c00902fa0126024815f00aa012443e80350b0e014419980d5030e10540518203040e119c0d98383254d01560458587096600fc0b680e701aa061c20a8203040e0644094878280a303540d4817b175601441f7953e80930bac087808b0b0e00d40c18193011e029c24582bf230e1d943b58fd50fda20dc8b891310b2a01240bf9241050e120402a81990a1605b41e34049883a01242c5860521d601dc38c8199030e01ac830404980920bac1d9408b84661a24038c00902f901ae0d4953e80ab05ec7f7867080a305ec98186708067026479a9318803b08bc0d340119f0a083c1da802b04c20ba2006c305170100260048037006600340ce848b00220ab43e6817101361d7c3ab8fe31e7601ac119924100aa0a1a008c17f0012003401980110eca1d6400e81f7043d00768ff8011841e00340ce8011006e3d44028806b06220c040c1815b0626011433f802b003a0a1a035c19d001a00241b787cc801b00d40c9800d00d501b610e84e90f1d01ae00487cc8047006ca41400d80463fac3ab8f371e76122c0358199032a061400680b080d73fac3ab8f3b091601563bf82b50e6e) (q (ReplayFast.packedGroup 6 0x4ab429c86f7001205f4842837f01d1004e25982328023191c0154009801201fa006c00900f9001e0088007000a000c02c8b3101ee37c4087821f02e2001c0028df100060164598826f002203dc11b82b101321d5c79b9529032200341cb83a51806073a006c0052a52185c1718059166207cc000912922c2006c02d9521037a1fea001c005000e000c005c5dd0465000e0018011000a37c4087818f00060044003800b002600146f8810f03e600540a181ed00ce008c01e800d000900561c7818e802700146f880030022043c0c7800516620036308819a8017000c008800701ee001459886111be2043c04685dd0009000e0088007000a37c4087805b00ce000c19480f705c203c45988a71002600340058123008a083c5be838f0f22475c7c2802b023e503c08c82d5072e03bc5598a8b0b5e0734a548395004500360028011000e03dc5988df1021e0b840b9800d0f1e0932009c0050022001c00180f7166203c419484b3049a11f438a94a917c20bbc237400b800a0044003800301ee2cc430883d314e203c46f8810f0652004c1b4800b17aa2bf2005c005002237c4087800b05c1004e5698005002203c46f8810f05c2004c0058afc80270d4c63a8389238e2bb2001c013000e00146f8810f00ce005400181f5043e07cc0f681cf071e05c40a182ad004a08dc01986f70082008c699851722de0064076802901210106003800303da004c0028df1021e087c0b88015039e07cc1c78143055a009401ec237045e088a012c77f294a02d45014003804a019c0118177002a004c0028b3100061dfca5280b5275d000e0028df1021e03fc3ad90931662001c2598ad3055a07040228002804b001459880150e2a1e3c5f08333085900560098011000a37c40878067028a003400a8b31004a008c23e87150aaa2f848b78505007a4dfc3ab8f370e2a44741cb90a9081252a201ec0051be2043c161842c804b00942018674804b03fc3ab875b0eba3cdc8498f61069900560038232802700146f8801101ea001c1378b310c22019c23a819b0046014c0cb4011800a00444358b308023001c00281f300b6010c2128f8c800f03e48a98013002200149b080471be2043c8cc844f086e10ec23084670b2a001c099813b0556048c0ba82b101321d7c7f180250029001e0028df1008e4d842ca919900b6001c07880f5063e0abc01e8325005247ec061885710be3cdc3b081bf0322001407880291be203d408782e100b61fec109916102e600ac0ab916d075900f60029361008e03c402d8056800f16548cc800526c2011c6f8805b007200f4127800704fe4aac159875f1fc6010402bc2e3241214fc1814041800a37c48cc827f23f6098a01ec595000a37c40879419055a1d7c7f18025007a096c186403d8b2a001402d803d23f60b1401480c30322015c3fd821322c200ac0ab804080af064400281b9008307c40e2403d800a016c19780290186064402081b9007901060c88005065e00a402d87fb042645840158157007b07c40e4402980b60b7c16d87fa804b001402d82e32a5234240129208802700447e3800526c2011c02d806700460cac24895290c2e113c21d8013004b0fd41814015855647ec0884013a6c2011c02d9209016a047404f80848023001402d8fdf02722d5c2f6844d0272134427f400d801a06bc170400d835e059416a400b80ba03d2002c009007a0024009809d0016015c008800500c21144004800d0b2a02046c280ac8027002400283cf00c10036004800d021e034401490570012072c28586ff02e60f7c0ff90390e0a0abc056401180120014030804300224d9c04e4011801200f4228800b00ae00140308297015a02040068029055e09a4087877701a10016004800503fe002c02b800d0052043c0688fc7013a455401e40058012003404980130016015c01482b1057a020c9ad875f1fc61ea400880ad0b3e4b0492080d7002a09a41458f33000a08245c39237020627ec2f489fc802b114436c401180120034014800b00ae0ac49ad875f1fc6024c0098451057a020c0228297294e050409c952f23f617ec06b400b80120044005809d08fa1c54a49400b801200942ca800b03fe0164006810f002a0342012c00900160044a548059001a009403981cb013a083405681ff021e034401e857b00c60102039c009001a043c068809d039605a4021818f00c60a22008c009001607fc02c800d021e034401482bd010612bc00880ad00e652a401e809d004a15ec0e58169243e20d43b080410cc6010c0304041801252a404e80d1243e20bc3f788331fea142c0b480410c2200a413880611fda0dfc37b83b92262039c42682a70452089c8c740738012184402c82bd010616540398fbd0e1613cc1d38213054e0ba4a56834f183d01ce00480590972027400ac025024e072a008c20d008a1e4400884a70b5d002e0048059001a0af40238479089a1734005400d80120af4041801500ae01cc278860f08f2178c023844d086e0034185841680e70024039806103fe005402b866d011201d42ca803d149a02742bd882280eb00240ff801500ae01cc0308f4323ba027200ac00900ea02b4022828f057a020c655820f20b22df4a4790ed002a0da4165905d04ce0ebc2eb8316802b0024039806100ea02b4107804501062df415e948f21da00ac3c88cab051e) (ReplayFast.packedGroup 6 0x5407440739ff60022038d01b001101bea07800880db0054070406b81860022032c4910011018e00a866e80c30b8c004405f802a106202ec01502bd016e00a82a080af016c004405381960022028c0c70011013e0dd8008808706940044041816a002201fc0b7001100f60628008807732f40044039a082002201ac01506a22e22019d0ad001100b65d28ba70e6a2e6200ac017002900ae004812b0c850056175887d00661f3400a8093005a00242e7802a806719ac004815b05d621f416c80330c2e0b9c87d85d305e500ce004829b05b24e7200ac01502f900c61db83b9078215040b0402f95de00bc39c8735178d00be5e4873b17e100b6004803b050d00ae0388166805330742758f2a804b11d4004401f8b4e002200ec1bb0d39006e356843c802f0024819848f003a0fbc00b80c7014a004401086ed0551005e0be87cb02be40cc00d88890a46007c3e58017004a00741f78029055a475c0bf4029802e006c2918889003e40ac3af8ff520661f2c01288890036148c00f9033003a0fbc8eb8029056a01ac9fb402980520be2012c0e9046e088c0f6826f01ee0ac437f86050f31005e81987cb0b0e007436283110362123c00b86870a36003c37687232376518c33786f321920d442ea8432802f40cc00e83ef0d8a0c4400b401b8036205c0b340178e4e406c1f9801700424c2c8ae401b804a059c1758475003500763a2816720661d142c391830a360c440d89091036e1f2c00e866f1f7a54fc001847316ea123c0158615028e1dbc01684af02fa141404a875d1ec214e437b94d4805740cc3e5801d0cde000c0be858716ea06644448745003e00bc0b784a90eba3d8411990330b0e460c28d8311036242440db87cb003a19bc7de850529a61bdc7ab40258f96057a00ec7cb02be40cc0c987451112007c00e8025005309cc0bf401d8362161ca9f8029003a0292014c0290e8a161c8c1851b036215b40db953f062205743e5802b0b0e460c0d8953f062211cc84886ab0c7100ae074823101ee088c11b86ff006500a63a28587036254fc5ba81630ede031c5144025a06606c42c3856d09a200ac0b18029004a0d7401884e109c607ba018c1630362161c2b684d121220c444488af4804b00ac01881b10b0e15b4268909106220092018c1630b0e04fc2098af4805306c42c390910f960c44444848f29ce00a409f838915e900ae0d885870ada134484887cb11120c4424781c30056539c01483910712124c0ac402b96662d845628b6f00562db401880f307722d52018c733077e2d62015c72b06924d0415d402984b20da2012c48f2191007600b80c70141006e074823280231c9c0df80108033123c0044015a10a0022001d27d0005004e247866480070024001936713fe006c231846d01720a92008c3f30181003601a8ab080172dbc5b5872916d9000e0048a6d0902059c00187cc800f1abc18d40058dfe15ec3e28b15077e2f92000c00d000a0004062886b16623db41194001801a0004002848f0a3a06ec812805b0cb6222c1d282df05b654140b080190ff50006000800d000e002c011400782fa004c1d88011001a0014247800704664b8c3ab875b0eba3cdc8498f61069a4b8c3ae879b0ebe3fd4006800500b6070415681a70af61efa003c00d000a123c1d880110002001c9b084bb006e02543ad875d21263d840128333038a070400a801d039100960068007095e00c2009c011001a001c25780051be2065c09d850b0072004c7f54011802200340028b3107d608ca008c00d0b9a004400685cd046605f400384af004a06bc014949b22fe10fc2ca84d28053003401281af000e130425c85cd0466001423484af0c3238ea012c00500b601b47e04001801a001402c8b3104660094000803f1f8e093418f844d007a00ac16a80290322076201fc44d1a12129201ec00500b200046f8824f094a03d2012c00d000e001402c8b3104663f1c2578df102e2009413f825725d21d747b082fc804b00340028059166208cc0038fc702e212bc01b80250eb61d748498f61005600f41248031039100f6006800500b6016459882331f8e11340238491000e05c4012875f1fea1d6c849875d00561e6c01b84af056200f40da92031ffe03f201ec00d00b2001459882331f8e001c0b880250eb6424c3ae8f61005600dc2579155034e00c690192a1039a07c2015c00d28560012014d52900090096002809925d2013a006c029001a009400f8065020a0b6415c82e507860a543ab8f370056068c30b874f00be0a9a015c01f04960032014c0250572003400f814f01d208cc01482e5056200dc0374029804a003407480770465009600f84750019002e0028007097e002a008c20f008a001402d8011000d005611d877a800700241198003002a00c497b40158466000c012801501d2046c1434025800608cc0c9800900b2148c59880e9003e0a1c012817d0376444a012c12d096605cc64691dd14a205fc2ca8331271500562478178800708cc0018199002a001401240158332009425981990a460154598805910d6005419240258a46007c6a98051070d000e0018198802b00fc28592e3002721c4989875b039a0f42001c233024e16542918013003e001459886410006123c2918611080214645a7863c8027142c29180550466004c093919d0b2a1dd4849875d105e))) (q (ReplayFast.packedGroup 6 0x3402f805a80170014134800b00b2000c00b800f8012017400f8067014a006402b80010066008c035801102ee009a005c00f000a017400583ff003a17a42f98020803b003c02e800b07fe001400e85ed0bea008600b80090126029c00f806703a20a040088079029a097200ec009001e024c02e800b07fe01d4002801f06d600bc00e801700ce15740e88281002201ec27f84af04b900762258232801f01040058005003a17b411c85e906d6003c362805d00160ffc00f8051014e321c1e294bd07dd0076010800f803a007a005c00504d2007c00780630be617a4010800b003b005c052400b801201d402e800b04924ba43af8ff505fe00e4aa8400b803a002a010cf2b014d007602e82b105fe1ee43ac91268017002402e82311e560934158800a801f2f2414380090dfe059a005cf672221001600b8009000a007c0058057007a01b400080190066074464382c3001a01ac0bb92e9056a1d7c3ae88371ec2003c39687390dfe023c02c830d002608cca7d845506f1004e02380a1163211e421c84bb002616b2007c009003e00040e8803d00da4ba43ae8f610ebe20dc02b8019006601ac15a800d006e05dc00882c3190e2e8c398873b22fa14ec22a845d0966192412a8233061a023c02380a11719002e002800b003a007c007802f0506019c00180a700c6012c23d802a801f0014005801d0d8a007c0338003014e012c23d800f00920d5c8ae401d803e2fd414180670006029c0e9806280170fdc005800d03f2009400f80670006029c025847b012e4572006c009003e015c01e806d00ba000400c81d1002201ac97482b5216d002e00f803303f2009400f802d000a00742b0800b003a1584002801f001a01a40218496801b158400a838b0019007600a838b0702001400f801d004201a4014803b007e010e03380030083112c053403f979e1cd45e6403b83f2009400f802d80ce000c05394bd00c500a600f804100522ed402e82ed172d00a600a8381003e01040148bbf176607945ca4029802a0e0400f80410e5200a45db8bc103ca00b2014c01507020f9c00f803f008215940148bbd176207945c94029803e127c033800308f6029a010c01f008200845558a9d1546079454a4021803e01040108aa115360bb402e40218e6a2a7c55381e51531007600280210aca00541c5801f007e07e4012801d0006029c27e847b249d0076033801e800b007c00e800503ce01ba002c009003e0074020805d000a014c0f1805103d2077c021876f0a6a17bc014803b00d20c9c55e403b95222a1c39c8a8c80532c1c57d87391605001601480a7003e0074002803300ce11ec0258065007500ce0048191000200f40e8809500224f4c0364005803a013c0024029801200740c8805d003e0164001801700ce01b402780010046100c9e98e38803b002402a801f002e020400e805900060fbc033805700e200cc232846707922ee40c7401d80aa1b0c0538061009600a423d86a700ca0fbc0198005003a0d5c28e809a80cb01dc0154061802e029c00c86c3003e019c02b8047014201c42128087013e0e4c0454055802e01cc0538065000a00ec030807c807700a42ec803a800b002400b80a700ba1b0c00f80630f9a000402a8067009611ec04b808300fe00140e44083801209148ae400589ce001203fc50b0002017409681210f2e4134857828680e7002400b801900ba007c02c800300ce01b402b8001004605dc201806b01320ad43af87571fea3cdc17d83f700ca063c71c911f072e0f22032c51d011a1374032406f871a005202fc20f00dd0126019861708e100ce00787268043164c27c401f802e00cc010800300ba012400883ff02e6002400c801f031e282c041809107020e345008a071f52286a024c0210006002400f876f189d00ce004802100b20174011801703a20ffc096805f0012000c12681d102e2016402e82ad024a3e142e0818f0fd2282c03f86690dc50086004803304920174024824d0562290c010806280bf28dc05489f88067012402e8033063e005c0479383050100ce37f8049002e00cc00882e1006e05dc802860500420c32019c6ff00ba05cc2bd915500020ffc0968fa10a16007c16a40218066008403940499eda029a012c35506c2017a004c0af0b06144400b8019015a0124055802500c6019c0538a7508ee12fc827800929260efc541873314b102be0129243014d02b60128075299608ca024c049002e0752024c0ab015a0174024823308ee12fc94c93b30b2a0b243d18136815b009403a40ab804a01d41198477008e12fc05084368107020c02f409181060242054c08507162d92053c07504650296033806d80020b82033c06700d9016e033805a810f021c0c140a3852e060a03dc07b030501e603c8182814311340c1409f8272060a04ec4510305011e0238182808b01140c1405380a6060a01ec03d0305015e02b818280571b14015409b803212aa008c01100b9019600c85728077019401d401d8a3a0072007c019001d025e00c840e812b005c0278e38810f015c04340918712017a047c0010501002600780088023100c17040098022002200ec01d0011004e0098008802b00547d8408d96ea0022045d0c9001102268588008810b00545ea408396e20022040c015061d01fe00a833a80fb002400a8cf280ef3f2c00440758012) (q (ReplayFast.packedGroup 3 0x1435680038f221c5a000c005000218cc3178017001616dc002870b0006007c03380a3008a027400c84cd0802146410840018012002c02c805d0b6e000c002801f2566005c0038033014a028c00080230062100c0bb84f48017002c003801f00ae014c01980888017002400286f7003e001c02b803d00a60004019806d0046017400580190586321c1868133006e05dc11792e900d609ac047875b0eba1c2c00990930fde3d849f08233226212cc1fc94370a7638e42ba808c800f002400b8019000a007c0338003014e11ec025831b000e006a005c01f007a003a002c0170016009401a8005071202140fc83f7002a) (ReplayFast.packedGroup 1 0xac80090002002c00280070d62000a003c00b000e0004053804d270d001e00480010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39198 : (runProg 6 (evenMask 217) (s39198,get4 s39198 0) p39198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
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
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h47 h56 h74 h85 h86 h94 h99 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z826,(R Z4752 u8 8),Z826,Z826⟩,⟨(R Z1627 u30 30),Z5974,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2699 116),(R (R Z7086 u35 35) u99 99),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z188,Z3862,Z188,Z188⟩,⟨Z1016,(R (R Z4899 u8 8) u56 56),Z1016,Z1016⟩,⟨(R u101 Z1941 101),(R (R Z6315 u35 35) u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),(R (R Z7444 u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4192,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1232,Z5145,Z1232,Z1232⟩,⟨(R u108 Z2274 108),(R Z6605 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3175,(R (R (R Z7773 u35 35) u99 99) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z705 94),Z4488,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1421 91),(R Z5453 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2460 u44 44) u47 47),Z6871,(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R Z4768 u8 8),Z892,Z892⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6038,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2760,(R (R Z7143 u35 35) u99 99),Z2760,Z2760⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z3984 u8 8),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1036,Z4977,Z1036,Z1036⟩,⟨(R u57 Z2070 57),(R Z6370 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2954 57),Z7502,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4276,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5181,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6722 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u111 Z3251 111)⟩,⟨⟨(R Z749 u47 47),Z4556,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z5505 u56 56) u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2562 u52 52),Z6929,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3479⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z932 u86 86),(R (R Z4807 u8 8) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1831,(R (R Z6134 u35 35) u99 99),Z1831,Z1831⟩,⟨Z2806,(R (R Z7311 u35 35) u99 99),Z2806,Z2806⟩⟩,⟨⟨(R Z350 u69 69),(R Z4040 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1167,Z5081,Z1167,Z1167⟩,⟨(R u108 Z2155 108),(R Z6464 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4336 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1363 27),(R Z5221 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2366,Z6779,Z2366,Z2366⟩,Z3321⟩,⟨⟨Z771,Z4620,Z771,Z771⟩,⟨(R u94 Z1545 94),Z5637,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2585,Z6976,Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z979 91),(R Z4866 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),Z6256,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2856,(R (R (R Z7369 u35 35) u99 99) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z405 u104 104),Z4116,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1189 85),Z5109,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2258 108),(R (R Z6577 u35 35) u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3117 57),(R Z7665 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4408 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5399 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2418 111),(R (R Z6820 u35 35) u99 99),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3380⟩,⟨⟨Z806,Z4692,Z806,Z806⟩,⟨(R u27 Z1572 27),Z5841,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2680 116),(R Z7026 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z830,(R Z4756 u8 8),Z830,Z830⟩,⟨(R Z1632 u30 30),Z5990,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u37 Z2708 37),Z7093,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z192,Z3868,Z192,Z192⟩,⟨(R u116 Z1022 116),Z4911,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1962 37),(R Z6319 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),(R Z7452 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4228,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1236,Z5156,Z1236,Z1236⟩,⟨(R u37 Z2284 37),(R Z6618 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3192,(R (R Z7785 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨Z712,Z4508,Z712,Z712⟩,⟨(R u91 Z1425 91),(R Z5474 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2474 108),(R Z6883 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,(R Z4781 u8 8),Z901,Z901⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7150 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z317,(R Z3996 u8 8),Z317,Z317⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5014,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u121 Z2106 121),Z6380,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7522 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2336,(R (R Z6739 u35 35) u99 99),Z2336,Z2336⟩,Z3265⟩,⟨⟨(R u111 Z754 111),Z4572,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u94 Z1483 94),Z5526,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u116 Z2570 116),(R Z6938 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4812 u8 8) u86 86),Z936,Z936⟩,⟨(R (R Z1844 u44 44) u52 52),Z6160,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2830 u56 56),(R (R Z7334 u35 35) u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z382,Z4060,Z382,Z382⟩,⟨Z1173,Z5086,Z1173,Z1173⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6534 u35 35) u99 99),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7566 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z622,(R (R Z4355 u56 56) u86 86),Z622,Z622⟩,⟨(R u27 Z1369 27),(R Z5318 u86 86),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2372,(R Z6785 u104 104),Z2372,Z2372⟩,Z3339⟩,⟨⟨Z781,Z4644,Z781,Z781⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5748 u56 56),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2594,Z6998,Z2594,Z2594⟩,Z3574⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨Z989,(R Z4874 u8 8),Z989,Z989⟩,⟨(R u101 Z1894 101),(R Z6262 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2889,(R (R Z7376 u104 104) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4131 u86 86),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1199,Z5113,Z1199,Z1199⟩,⟨(R u108 Z2262 108),(R (R Z6589 u35 35) u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),(R (R Z7735 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z675,Z4428,Z675,Z675⟩,⟨(R u91 Z1393 91),Z5406,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2429 111),(R (R Z6839 u35 35) u99 99),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3386⟩,⟨⟨Z812,Z4708,Z812,Z812⟩,⟨(R u91 Z1586 91),Z5850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2686 116),Z7056,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),(R Z4760 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1643 94),(R (R Z5995 u35 35) u99 99),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7116,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3876,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1028 116),Z4919,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z2000 101),Z6343,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,(R (R Z7459 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4248,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1246,Z5163,Z1246,Z1246⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6624 u104 104),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨(R u94 Z3202 94),(R (R (R Z7796 u35 35) u99 99) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R u91 Z1429 91),(R Z5485 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z6895,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3463⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3746,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z907,(R Z4792 u8 8),Z907,Z907⟩,⟨(R Z1737 u38 38),(R (R Z6068 u35 35) u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,(R Z7162 u128 128),Z2790,Z2790⟩⟩,⟨⟨(R Z324 u8 8),(R Z4012 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1111,(R Z5053 u56 56),Z1111,Z1111⟩,⟨(R u10 Z2126 10),Z6456,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2979 121),(R Z7530 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4304,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1307,(R Z5193 u86 86),Z1307,Z1307⟩,⟨Z2348,(R Z6747 u128 128),Z2348,Z2348⟩,Z3271⟩,⟨⟨(R u111 Z759 111),Z4588,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u94 Z1529 94),(R Z5568 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2577,(R Z6945 u128 128),Z2577,Z2577⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u27 Z947 27),(R Z4843 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6168 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2838,(R Z7354 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z390,Z4072,Z390,Z390⟩,⟨(R u85 Z1178 85),(R Z5091 u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u111 (R u108 Z2203 108) 111),(R Z6540 u104 104),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7649,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z643,(R Z4368 u86 86),Z643,Z643⟩,⟨(R u91 Z1380 91),Z5342,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R Z6792 u128 128),Z2378,Z2378⟩,Z3352⟩,⟨⟨Z796,(R Z4660 u56 56),Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z5785 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),(R (R Z7007 u35 35) u99 99),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3579⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3837,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1000,(R Z4883 u8 8),Z1000,Z1000⟩,⟨(R u101 Z1899 101),Z6282,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),(R (R Z7402 u35 35) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5129,Z1206,Z1206⟩,⟨(R u108 Z2266 108),(R (R Z6593 u35 35) u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),(R Z7742 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4448,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1397 27),Z5415,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 Z2433 111),(R (R Z6850 u35 35) u99 99),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3413⟩,⟨⟨Z817,Z4724,Z817,Z817⟩,⟨(R u91 Z1596 91),(R Z5869 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2691 116),Z7062,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R (R Z4764 u8 8) u56 56),Z884,Z884⟩,⟨(R Z1657 u128 128),(R Z5999 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7136 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3883,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1032,(R Z4963 u86 86),Z1032,Z1032⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6365 u35 35) u99 99),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R Z7466 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4260,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u86 86),Z5176,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z6628 u104 104) u128 128),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3211,(R Z7815 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z729,(R Z4540 u56 56),Z729,Z729⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5493 u86 86),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2548,Z6922,Z2548,Z2548⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R (R Z4803 u8 8) u86 86),Z924,Z924⟩,⟨Z1761,Z6106,Z1761,Z1761⟩,⟨(R Z2802 u86 86),(R (R Z7298 u35 35) u99 99),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z336,(R Z4024 u8 8),Z336,Z336⟩,⟨Z1155,Z5074,Z1155,Z1155⟩,⟨(R u108 Z2144 108),(R (R Z6460 u35 35) u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R (R Z7537 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z600 108),(R Z4320 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1348,(R Z5216 u86 86),Z1348,Z1348⟩,⟨(R Z2354 u38 38),(R (R Z6770 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3280⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R u94 Z1536 94),Z5575,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z2581 116),Z6953,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3546⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3811,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u91 Z967 91),(R (R Z4855 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),Z6240,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,(R (R (R Z7362 u35 35) u99 99) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z401 u104 104),Z4096,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1184,(R Z5099 u86 86),Z1184,Z1184⟩,⟨(R u108 Z2253 108),(R (R (R Z6569 u35 35) u99 99) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R (R Z7658 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),Z4388,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5369 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2411 111),Z6800,(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),Z5805,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2675 116),(R Z7014 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3594⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨(R Z1011 u52 52),(R Z4887 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1937 101),Z6310,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2930 121),(R (R Z7425 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4176 u56 56),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5137,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),(R (R (R Z6597 u35 35) u99 99) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3160,Z7756,Z3160,Z3160⟩⟩,⟨⟨(R Z695 u30 30),Z4468,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1401 27),(R Z5445 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2450,(R Z6857 u104 104),Z2450,Z2450⟩,Z3420⟩,⟨⟨Z821,(R (R Z4736 u8 8) u86 86),Z821,Z821⟩,⟨Z1615,Z5958,Z1615,Z1615⟩,⟨(R u116 Z2695 116),(R (R Z7073 u35 35) u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z827,(R (R Z4753 u8 8) u86 86),Z827,Z827⟩,⟨(R Z1629 u30 30),Z5976,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2700,(R Z7087 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z189,Z3863,Z189,Z189⟩,⟨Z1018,(R (R Z4900 u8 8) u56 56),Z1018,Z1018⟩,⟨(R Z1957 u104 104),(R (R Z6316 u35 35) u99 99),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2936 121),(R Z7445 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4196 u86 86),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1233,Z5150,Z1233,Z1233⟩,⟨(R u108 Z2275 108),(R Z6606 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3180 u30 30),(R (R (R Z7774 u35 35) u99 99) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z706,Z4492,Z706,Z706⟩,⟨(R u91 Z1422 91),(R (R Z5460 u56 56) u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 (R u108 Z2462 108) 111),Z6872,(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R (R Z4769 u8 8) u86 86),Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6040,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2771,(R (R (R Z7144 u35 35) u99 99) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z3988 u8 8),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4984,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z2086,(R Z6371 u104 104),Z2086,Z2086⟩,⟨(R u57 Z2955 57),(R (R Z7503 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5182,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R Z6723 u104 104),Z2329,Z2329⟩,(R u111 Z3253 111)⟩,⟨⟨Z751,Z4560,Z751,Z751⟩,⟨(R u94 Z1476 94),(R Z5506 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2563 u52 52),Z6934,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,(R (R (R Z4809 u8 8) u56 56) u86 86),Z933,Z933⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R Z6136 u35 35) u99 99),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨Z2824,(R Z7312 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z352 u69 69),(R Z4044 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1168,Z5082,Z1168,Z1168⟩,⟨(R u108 Z2157 108),Z6469,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7545 u104 104) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4343 u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1364 27),(R Z5308 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,Z3322⟩,⟨⟨Z777,Z4628,Z777,Z777⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5695,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2586,(R (R Z6992 u35 35) u99 99),Z2586,Z2586⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z980 91),(R Z4869 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),(R (R Z6258 u35 35) u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2857,(R Z7371 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨(R u85 Z1190 85),Z5110,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2259 108),(R (R Z6578 u35 35) u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3118 57),Z7675,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5400,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2420 111),(R Z6821 u104 104),(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3382⟩,⟨⟨Z808,(R Z4696 u56 56),Z808,Z808⟩,⟨(R u91 Z1580 91),(R Z5847 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2682 116),(R Z7035 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z852 u21 21),(R Z4757 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 Z1634 94),Z5992,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 Z2729 101),(R (R Z7109 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z193,Z3873,Z193,Z193⟩,⟨(R u116 Z1025 116),Z4912,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1974 37),(R Z6320 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R (R (R Z7453 u35 35) u99 99) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4232,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1237,Z5158,Z1237,Z1237⟩,⟨(R u37 Z2285 37),(R Z6620 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u94 Z3193 94),(R (R (R Z7786 u35 35) u99 99) u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4512,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1426 91),(R Z5478 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),Z6886,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,(R Z4782 u8 8),Z904,Z904⟩,⟨Z1726,(R (R Z6065 u35 35) u99 99),Z1726,Z1726⟩,⟨(R Z2778 u38 38),(R (R Z7151 u104 104) u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4000 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5040,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2109 121),Z6395,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),(R Z7523 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4296,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5190,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,(R Z6740 u104 104),Z2341,Z2341⟩,Z3267⟩,⟨⟨Z755,(R Z4576 u56 56),Z755,Z755⟩,⟨(R u85 Z1487 85),Z5549,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2571 116),Z6940,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z938 27),(R Z4819 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6162,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2831 u56 56),(R Z7335 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z384,(R Z4063 u86 86),Z384,Z384⟩,⟨(R u85 Z1175 85),Z5087,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z6535 u35 35) u99 99),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z3052,(R (R Z7643 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z639,(R (R Z4356 u56 56) u86 86),Z639,Z639⟩,⟨(R u27 Z1377 27),(R (R Z5323 u56 56) u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,Z6787,Z2374,Z2374⟩,Z3340⟩,⟨⟨Z783,Z4652,Z783,Z783⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5749 u56 56),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2616 u52 52),(R (R (R Z7001 u35 35) u99 99) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3830,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z990,(R Z4876 u8 8),Z990,Z990⟩,⟨(R u101 Z1895 101),(R Z6263 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2892 116),Z7385,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4132 u86 86),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,Z5114,Z1201,Z1201⟩,⟨(R u108 Z2263 108),(R (R Z6590 u35 35) u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R (R Z7738 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4432,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1394,(R Z5412 u56 56),Z1394,Z1394⟩,⟨(R u111 Z2430 111),(R Z6840 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3388⟩,⟨⟨Z813,(R Z4712 u56 56),Z813,Z813⟩,⟨(R u91 Z1590 91),Z5860,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2687 116),Z7058,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4761 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1644 94),(R (R Z5996 u35 35) u99 99),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u101 Z2738 101),(R (R Z7128 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1029,Z4927,Z1029,Z1029⟩,⟨Z2016,Z6344,Z2016,Z2016⟩,⟨(R u57 Z2947 57),(R (R (R Z7460 u35 35) u99 99) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4252,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1247,Z5164,Z1247,Z1247⟩,⟨(R u101 Z2307 101),(R (R Z6625 u104 104) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3203 94),(R Z7805 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z725,Z4528,Z725,Z725⟩,⟨(R u91 Z1430 91),(R (R Z5490 u56 56) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2537,Z6899,Z2537,Z2537⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z4797 u8 8),Z908,Z908⟩,⟨Z1755,(R Z6070 u104 104),Z1755,Z1755⟩,⟨Z2793,(R Z7171 u128 128),Z2793,Z2793⟩⟩,⟨⟨Z332,(R Z4016 u8 8),Z332,Z332⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨(R u10 Z2135 10),(R (R Z6457 u35 35) u99 99),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2980 121),(R (R (R Z7531 u35 35) u99 99) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4308,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u10 Z1321 10),(R Z5204 u56 56),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2350 u38 38),Z6764,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3274⟩,⟨⟨(R u111 Z760 111),Z4592,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u94 Z1530 94),Z5569,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z2578 116),Z6949,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3791,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z953 27),(R Z4846 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1878 37),Z6236,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2839,Z7356,Z2839,Z2839⟩⟩,⟨⟨Z391,Z4080,Z391,Z391⟩,⟨Z1181,(R Z5093 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2250 108),Z6562,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7652 u35 35) u99 99) u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z644,Z4372,Z644,Z644⟩,⟨(R u91 Z1381 91),Z5357,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,Z6794,Z2379,Z2379⟩,Z3353⟩,⟨⟨(R Z798 u8 8),Z4664,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z5786,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2627 116),(R (R (R Z7008 u35 35) u99 99) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3589⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3840,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1001,(R Z4884 u8 8),Z1001,Z1001⟩,⟨(R u101 Z1901 101),Z6293,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2924 57),(R Z7403 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4160,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1212,(R Z5134 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2267 108),(R (R Z6594 u35 35) u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3150 121),(R Z7745 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4456 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1398 27),Z5416,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2434 111),(R (R Z6853 u35 35) u99 99),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3415⟩,⟨⟨Z818,Z4728,Z818,Z818⟩,⟨(R u91 Z1597 91),(R Z5870 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2692 116),Z7065,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z4765 u8 8),Z885,Z885⟩,⟨Z1659,(R Z6000 u104 104),Z1659,Z1659⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7137 u35 35) u99 99) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3976 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1033 116),(R Z4964 u86 86),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6366 u35 35) u99 99),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),(R (R Z7467 u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u86 86),Z5177,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6664,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3213,(R (R Z7817 u104 104) u128 128),Z3213,Z3213⟩⟩,⟨⟨Z735,Z4544,Z735,Z735⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5495 u56 56) u86 86),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2558,(R (R Z6923 u35 35) u99 99),Z2558,Z2558⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,(R (R Z4804 u8 8) u86 86),Z929,Z929⟩,⟨Z1762,Z6108,Z1762,Z1762⟩,⟨(R Z2803 u86 86),(R Z7299 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4028 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1156,Z5076,Z1156,Z1156⟩,⟨(R u108 Z2145 108),(R Z6461 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7538 u35 35) u99 99) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R Z4327 u86 86),Z608,Z608⟩,⟨(R u94 Z1351 94),(R (R Z5218 u56 56) u86 86),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2355 u38 38),(R Z6771 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3283⟩,⟨⟨(R u111 Z765 111),(R Z4608 u56 56),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u94 Z1538 94),Z5584,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2582 116),Z6972,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R Z4861 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1882 37),Z6245,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2853,(R (R Z7364 u35 35) u99 99),Z2853,Z2853⟩⟩,⟨⟨(R Z402 u104 104),Z4100,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1186 85),(R Z5100 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2254 108),(R (R (R Z6570 u35 35) u99 99) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7659 u35 35) u99 99) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4396,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z5383,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2412 111),Z6804,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3375⟩,⟨⟨(R Z802 u8 8),(R Z4680 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5812 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2677 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3595⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,⟨(R Z1012 u52 52),(R Z4888 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1938 101),Z6312,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2931 121),(R Z7426 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z466 10),Z4180,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5138,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),(R (R (R Z6598 u35 35) u99 99) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3166,(R Z7758 u128 128),Z3166,Z3166⟩⟩,⟨⟨Z699,Z4472,Z699,Z699⟩,⟨(R u27 Z1402 27),(R (R Z5450 u56 56) u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2451,(R Z6860 u104 104),Z2451,Z2451⟩,Z3432⟩,⟨⟨Z822,(R Z4745 u8 8),Z822,Z822⟩,⟨Z1624,Z5960,Z1624,Z1624⟩,⟨(R u116 Z2696 116),(R Z7074 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z828,(R Z4754 u8 8),Z828,Z828⟩,⟨(R Z1630 u30 30),Z5981,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u37 Z2703 37),Z7089,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z190,Z3864,Z190,Z190⟩,⟨(R u116 Z1019 116),(R Z4901 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1958,(R Z6317 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2937 121),Z7447,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4212,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1234,Z5154,Z1234,Z1234⟩,⟨Z2276,(R Z6607 u104 104),Z2276,Z2276⟩,⟨(R Z3181 u30 30),(R (R (R (R Z7775 u35 35) u99 99) u104 104) u128 128),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4500 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1423 91),(R (R Z5469 u56 56) u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2465 111),Z6881,(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,(R Z4777 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6044,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7146 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z3991 u8 8) u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4987 u56 56),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u121 Z2096 121),(R Z6372 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),(R Z7504 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4284,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5187 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,(R u111 Z3257 111)⟩,⟨⟨Z752,Z4564,Z752,Z752⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5507 u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2565 u52 52),Z6936,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z934 u86 86),(R (R Z4810 u8 8) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z6138 u104 104),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R Z2827 u56 56),(R Z7319 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z380,(R Z4048 u8 8),Z380,Z380⟩,⟨(R Z1169 u21 21),(R Z5084 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2160,Z6472,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7554,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,(R Z4344 u86 86),Z618,Z618⟩,⟨(R u27 Z1365 27),(R Z5315 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2368,Z6783,Z2368,Z2368⟩,Z3327⟩,⟨⟨Z778,(R Z4636 u56 56),Z778,Z778⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5734 u56 56),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2587,(R Z6993 u104 104),Z2587,Z2587⟩,Z3570⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3823,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z982 91),(R Z4870 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),(R (R Z6260 u35 35) u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2858,(R Z7374 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4124,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1193,(R Z5111 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2260 108),(R (R Z6579 u35 35) u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),(R Z7677 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4416,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2424 111),Z6823,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3384⟩,⟨⟨Z809,Z4700,Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5848 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2684 116),Z7053,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),(R Z4758 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1635 94),(R (R Z5993 u35 35) u99 99),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 Z2732 101),(R Z7110 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3874,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z4914,Z1026,Z1026⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6337,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u121 Z2943 121),(R (R Z7455 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4240 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1244,Z5159,Z1244,Z1244⟩,⟨(R u37 Z2294 37),(R Z6622 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u94 Z3194 94),(R (R Z7794 u35 35) u99 99),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4516,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1427 91),(R Z5479 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2497 57),(R (R Z6892 u35 35) u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨Z905,(R (R Z4784 u8 8) u86 86),Z905,Z905⟩,⟨(R Z1734 u38 38),(R (R Z6066 u35 35) u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7160,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4004 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1107,(R Z5051 u56 56),Z1107,Z1107⟩,⟨Z2112,Z6396,Z2112,Z2112⟩,⟨(R u121 Z2977 121),Z7525,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4299 u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5191,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z6742,Z2342,Z2342⟩,Z3268⟩,⟨⟨(R u111 Z757 111),Z4580,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u85 Z1493 85),Z5557,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2573,Z6943,Z2573,Z2573⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z941 27),(R Z4824 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z6164,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2834,Z7337,Z2834,Z2834⟩⟩,⟨⟨Z385,(R Z4064 u86 86),Z385,Z385⟩,⟨(R u85 Z1176 85),(R Z5088 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R Z6536 u35 35) u99 99),(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7644 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z640,(R Z4360 u86 86),Z640,Z640⟩,⟨(R u91 Z1378 91),(R Z5325 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,Z6790,Z2376,Z2376⟩,Z3341⟩,⟨⟨Z784,Z4656,Z784,Z784⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5783 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7003 u35 35) u99 99),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3833,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z992,(R Z4880 u8 8),Z992,Z992⟩,⟨(R u101 Z1896 101),(R Z6264 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2898 116),(R Z7387 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,Z5118,Z1202,Z1202⟩,⟨(R u108 Z2264 108),(R (R Z6591 u35 35) u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),(R (R Z7739 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4436,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),(R Z5413 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 Z2431 111),(R Z6847 u128 128),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3390⟩,⟨⟨Z814,(R Z4716 u56 56),Z814,Z814⟩,⟨(R u91 Z1591 91),Z5861,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2688 116),(R (R Z7059 u35 35) u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4762 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1646 94),(R Z5997 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u101 Z2740 101),(R Z7129 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3880,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1030 116),(R Z4959 u86 86),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6362,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2948 57),(R Z7462 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4255 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u86 86),(R Z5174 u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z2310 101),(R (R Z6626 u104 104) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3204 94),(R Z7806 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨Z1446,(R Z5491 u86 86),Z1446,Z1446⟩,⟨Z2541,(R Z6900 u128 128),Z2541,Z2541⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R (R Z4801 u8 8) u86 86),Z909,Z909⟩,⟨Z1759,(R Z6072 u104 104),Z1759,Z1759⟩,⟨Z2800,(R Z7172 u128 128),Z2800,Z2800⟩⟩,⟨⟨Z334,(R Z4020 u8 8),Z334,Z334⟩,⟨Z1148,(R Z5069 u56 56),Z1148,Z1148⟩,⟨(R u10 Z2137 10),(R (R Z6458 u35 35) u99 99),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2981 121),(R (R Z7533 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,Z4312,Z596,Z596⟩,⟨(R Z1329 u30 30),(R Z5209 u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2351 u38 38),Z6765,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3276⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨(R u94 Z1532 94),Z5570,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2579 116),(R (R Z6950 u35 35) u99 99),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z4847 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z6237,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2840,Z7359,Z2840,Z2840⟩⟩,⟨⟨Z393,Z4084,Z393,Z393⟩,⟨Z1182,(R Z5095 u86 86),Z1182,Z1182⟩,⟨(R u108 Z2251 108),(R Z6566 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7654 u35 35) u99 99),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z645,Z4380,Z645,Z645⟩,⟨(R u91 Z1382 91),(R Z5359 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R (R Z6797 u35 35) u99 99),Z2380,Z2380⟩,Z3359⟩,⟨⟨(R Z799 u8 8),Z4668,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z5796,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2646 u99 99),(R Z7010 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3591⟩⟩,⟨⟨⟨Z172,Z3841,Z172,Z172⟩,⟨Z1003,(R (R Z4885 u8 8) u56 56),Z1003,Z1003⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6295,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2926 57),Z7405,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z460 10),Z4164,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1222 u8 8),Z5135,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2268 108),(R (R Z6595 u35 35) u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3155,(R Z7746 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z686,Z4460,Z686,Z686⟩,⟨(R u27 Z1399 27),Z5417,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R (R Z6854 u35 35) u99 99),Z2435,Z2435⟩,Z3417⟩,⟨⟨Z819,Z4732,Z819,Z819⟩,⟨(R u91 Z1598 91),(R Z5871 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2693 116),Z7066,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z4766 u8 8),Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6005,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R (R Z7139 u35 35) u99 99),Z2753,Z2753⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z3979 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u116 Z1034 116),Z4972,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6368 u35 35) u99 99),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2952 57),Z7476,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4268,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1252,(R Z5179 u56 56),Z1252,Z1252⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6667,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3220,(R Z7841 u128 128),Z3220,Z3220⟩⟩,⟨⟨Z738,Z4548,Z738,Z738⟩,⟨(R Z1470 u30 30),(R (R Z5503 u56 56) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2559,(R Z6924 u104 104),Z2559,Z2559⟩,Z3475⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3762,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z930 u86 86),(R (R Z4805 u8 8) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1763,Z6110,Z1763,Z1763⟩,⟨(R Z2804 u86 86),Z7301,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4032 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1157,Z5077,Z1157,Z1157⟩,⟨Z2148,(R Z6462 u104 104),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7540 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4328 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1357 u74 74),(R Z5219 u86 86),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,Z6773,Z2356,Z2356⟩,Z3317⟩,⟨⟨(R u111 Z768 111),Z4612,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u94 Z1539 94),(R Z5634 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2583 116),(R (R Z6973 u35 35) u99 99),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R (R Z4864 u8 8) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z6247,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2854,(R (R Z7367 u35 35) u99 99),Z2854,Z2854⟩⟩,⟨⟨(R Z403 u104 104),(R Z4108 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1187 85),(R Z5101 u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2255 108),(R (R (R Z6571 u35 35) u99 99) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3111 57),(R Z7661 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4400,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5388,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2414 111),(R Z6805 u128 128),(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3376⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z5814,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2678 116),Z7024,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3596⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨(R Z1013 u52 52),(R Z4891 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1939 101),(R (R Z6313 u35 35) u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z469 10),Z4184,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5139,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),(R (R (R Z6599 u35 35) u99 99) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3169,(R Z7767 u128 128),Z3169,Z3169⟩⟩,⟨⟨(R u94 Z700 94),Z4476,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1403 27),(R Z5451 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2455,(R Z6861 u104 104),Z2455,Z2455⟩,Z3434⟩,⟨⟨Z823,(R (R Z4747 u8 8) u56 56),Z823,Z823⟩,⟨Z1625,Z5966,Z1625,Z1625⟩,⟨(R u116 Z2697 116),Z7076,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z829,(R Z4755 u8 8),Z829,Z829⟩,⟨Z1631,Z5989,Z1631,Z1631⟩,⟨(R u37 Z2706 37),Z7092,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨Z1021,Z4910,Z1021,Z1021⟩,⟨(R u37 Z1961 37),(R Z6318 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),Z7450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4220,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1235,Z5155,Z1235,Z1235⟩,⟨(R u37 Z2281 37),(R Z6608 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3183 u30 30),(R (R Z7784 u35 35) u99 99),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),Z4504,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1424 91),(R Z5473 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6882 u128 128),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z4778 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6046,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7149 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z300,(R (R Z3992 u8 8) u86 86),Z300,Z300⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4988,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u121 Z2100 121),Z6377,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),Z7506,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4288,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5188 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2335,Z6734,Z2335,Z2335⟩,(R Z3259 u128 128)⟩,⟨⟨Z753,Z4568,Z753,Z753⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5508 u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2568 116),(R (R Z6937 u35 35) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z935 u86 86),(R (R Z4811 u8 8) u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R Z6140 u104 104),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨(R Z2829 u56 56),Z7333,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z381,Z4052,Z381,Z381⟩,⟨(R Z1170 u21 21),Z5085,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2168 u74 74),(R (R Z6533 u35 35) u99 99),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7556 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,(R Z4348 u86 86),Z621,Z621⟩,⟨(R u27 Z1368 27),(R Z5316 u86 86),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2371,(R (R Z6784 u35 35) u99 99),Z2371,Z2371⟩,Z3337⟩,⟨⟨Z780,Z4640,Z780,Z780⟩,⟨(R u94 Z1549 94),(R Z5747 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2592,Z6995,Z2592,Z2592⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z985,(R Z4873 u8 8),Z985,Z985⟩,⟨(R u101 Z1892 101),(R Z6261 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2886 116),(R Z7375 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4128,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1194,Z5112,Z1194,Z1194⟩,⟨(R u108 Z2261 108),(R (R Z6580 u35 35) u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7733 u35 35) u99 99) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z673,Z4420,Z673,Z673⟩,⟨(R u91 Z1392 91),Z5402,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2427 111),Z6827,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3385⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨(R u91 Z1585 91),(R Z5849 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2685 116),Z7054,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4759 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,(R (R Z5994 u35 35) u99 99),Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z7112,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3875,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R Z4917 u56 56),Z1027,Z1027⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6339,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u121 Z2945 121),(R (R Z7458 u35 35) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4244,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1245,Z5162,Z1245,Z1245⟩,⟨(R Z2299 u47 47),(R Z6623 u104 104),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3201,(R (R (R Z7795 u35 35) u99 99) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u74 74),Z4520,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1428 91),(R Z5480 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),(R Z6893 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R Z4791 u8 8),Z906,Z906⟩,⟨(R Z1735 u38 38),(R (R Z6067 u35 35) u99 99),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2781,Z7161,Z2781,Z2781⟩⟩,⟨⟨(R Z323 u8 8),(R Z4008 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1108,(R Z5052 u56 56),Z1108,Z1108⟩,⟨Z2117,Z6454,Z2117,Z2117⟩,⟨(R u121 Z2978 121),Z7528,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4300 u56 56),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5192,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z6746,Z2345,Z2345⟩,Z3270⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R u94 Z1527 94),Z5566,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2574,Z6944,Z2574,Z2574⟩,Z3510⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3786,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u27 Z945 27),(R Z4842 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1860 116),(R Z6166 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2837,(R (R Z7353 u35 35) u99 99),Z2837,Z2837⟩⟩,⟨⟨Z387,Z4068,Z387,Z387⟩,⟨(R u85 Z1177 85),(R Z5090 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R Z6538 u104 104),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R Z3074 u52 52),Z7646,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z642,(R Z4364 u86 86),Z642,Z642⟩,⟨(R u91 Z1379 91),(R Z5326 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,Z6791,Z2377,Z2377⟩,Z3351⟩,⟨⟨Z787,(R Z4659 u56 56),Z787,Z787⟩,⟨Z1553,(R Z5784 u56 56),Z1553,Z1553⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z7006 u35 35) u99 99),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,Z3578⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3835,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z995,(R Z4881 u8 8),Z995,Z995⟩,⟨(R u101 Z1898 101),Z6270,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7401,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,(R Z5123 u56 56),Z1203,Z1203⟩,⟨(R u108 Z2265 108),(R (R Z6592 u35 35) u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7740 u35 35) u99 99) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z680,Z4444,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z5414 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 Z2432 111),(R (R (R Z6848 u35 35) u99 99) u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3412⟩,⟨⟨Z815,(R Z4720 u56 56),Z815,Z815⟩,⟨(R u91 Z1592 91),Z5862,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2690 116),(R Z7060 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z4763 u8 8),Z883,Z883⟩,⟨Z1649,(R Z5998 u104 104),Z1649,Z1649⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7131,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3881,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),(R (R Z4962 u56 56) u86 86),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6364,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),(R Z7465 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4256 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u86 86),Z5175,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2311 101),(R (R Z6627 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3205 u128 128),(R (R Z7807 u104 104) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z727,Z4536,Z727,Z727⟩,⟨Z1447,(R Z5492 u86 86),Z1447,Z1447⟩,⟨Z2547,Z6917,Z2547,Z2547⟩,Z3470⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3756,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z918,(R (R Z4802 u8 8) u86 86),Z918,Z918⟩,⟨Z1760,Z6080,Z1760,Z1760⟩,⟨(R Z2801 u86 86),Z7293,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z335,(R Z4023 u8 8),Z335,Z335⟩,⟨Z1154,(R Z5073 u86 86),Z1154,Z1154⟩,⟨(R Z2138 u44 44),(R (R Z6459 u35 35) u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7536 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4316 u86 86),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1344 94),(R Z5213 u86 86),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2353 u38 38),Z6769,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3277⟩,⟨⟨(R u111 Z763 111),Z4600,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u94 Z1533 94),Z5571,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2580 116),(R Z6951 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z964 91),(R Z4852 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),Z6238,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,(R Z7361 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z396,Z4088,Z396,Z396⟩,⟨Z1183,(R (R Z5098 u56 56) u86 86),Z1183,Z1183⟩,⟨(R u108 Z2252 108),(R Z6568 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7657 u35 35) u99 99),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z656,Z4384,Z656,Z656⟩,⟨(R u91 Z1383 91),Z5361,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R Z6798 u104 104),Z2381,Z2381⟩,Z3372⟩,⟨⟨Z800,Z4672,Z800,Z800⟩,⟨(R u27 Z1560 27),Z5804,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2674 116),(R Z7013 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3593⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z1010,(R Z4886 u8 8),Z1010,Z1010⟩,⟨(R u101 Z1936 101),Z6296,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z462 10),Z4168,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1223 u56 56),Z5136,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2269 108),(R (R Z6596 u35 35) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,(R (R Z7747 u104 104) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z689 10),Z4464,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1400 27),(R (R Z5439 u56 56) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2449,(R (R (R Z6855 u35 35) u99 99) u128 128),Z2449,Z2449⟩,Z3418⟩,⟨⟨Z820,(R Z4733 u8 8),Z820,Z820⟩,⟨Z1606,(R Z5923 u104 104),Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z7068,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z890,(R Z4767 u8 8),Z890,Z890⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6020,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2758,(R (R Z7142 u35 35) u99 99),Z2758,Z2758⟩⟩,⟨⟨(R Z295 u69 69),(R Z3980 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1035 116),Z4976,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u57 Z2067 57),(R Z6369 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),(R Z7488 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u86 86),Z5180,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u101 Z2320 101),Z6721,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3234 u47 47),(R Z7842 u128 128),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R Z747 u47 47),Z4552,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5504 u56 56) u86 86),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,Z3477⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3763,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z931 u86 86),(R (R Z4806 u8 8) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R Z2805 u86 86),Z7304,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z4036 u8 8) u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1158,Z5079,Z1158,Z1158⟩,⟨(R u108 Z2154 108),(R Z6463 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4332 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1362 27),(R Z5220 u86 86),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2362,Z6776,Z2362,Z2362⟩,Z3319⟩,⟨⟨(R u111 Z770 111),Z4616,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u94 Z1542 94),Z5635,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2584,(R Z6974 u104 104),Z2584,Z2584⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R Z4865 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6254,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2855,(R (R Z7368 u35 35) u99 99),Z2855,Z2855⟩⟩,⟨⟨(R Z404 u104 104),Z4112,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1188 85),Z5103,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2256 108),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R Z7664 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4404,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5397,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2416 111),Z6819,(R u111 Z2416 111),(R u111 Z2416 111)⟩,Z3378⟩,⟨⟨Z805,Z4688,Z805,Z805⟩,⟨(R u27 Z1570 27),Z5840,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2679 116),Z7025,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3613⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,⟨(R Z1014 u52 52),(R Z4892 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1940 101),(R (R Z6314 u35 35) u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2933 121),Z7431,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4188,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5144 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),(R (R (R Z6600 u35 35) u99 99) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3172,(R (R (R Z7770 u35 35) u99 99) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z701,Z4480,Z701,Z701⟩,⟨(R u27 Z1404 27),(R Z5452 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2458 u44 44) u47 47),(R (R Z6862 u104 104) u128 128),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3437⟩,⟨⟨Z825,(R Z4751 u8 8),Z825,Z825⟩,⟨Z1626,Z5973,Z1626,Z1626⟩,⟨(R u116 Z2698 116),Z7085,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39198 ok39198)
