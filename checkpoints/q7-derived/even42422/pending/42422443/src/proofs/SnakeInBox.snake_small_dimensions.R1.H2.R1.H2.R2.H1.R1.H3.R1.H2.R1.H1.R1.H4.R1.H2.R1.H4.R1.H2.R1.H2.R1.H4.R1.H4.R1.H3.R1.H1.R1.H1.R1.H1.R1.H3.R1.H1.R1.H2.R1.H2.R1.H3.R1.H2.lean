import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s26448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 774706007795548188) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 127552476479496) (lf 1925325) (lf 1925325)) (node (lf 140753462198504) (lf 129757136912476) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1155211) (lf 1135014319756378152) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 126457260376166) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832853203) (lf 127552744914956) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 9445624766435030515744) (lf 17114816731) (lf 17114816731))) (node (node (lf 120409073885339) (lf 1144052853146370172) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 1062947927477813256) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 9530114062) (lf 8657838175) (lf 8657838175)) (node (lf 17249018081) (lf 1153030364848586822) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 1153019921904435236) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 8781713106670514438158) (lf 66527500755045) (lf 66527500755045)) (lf 3473719))) (node (node (node (lf 1204363) (lf 12080734260) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 900825489059872796) (lf 97318121824421) (lf 97318121824421)) (node (lf 778311) (lf 792708306576998408) (lf 778311) (lf 778311)) (node (lf 2056371) (lf 738675006653104154) (lf 2056371) (lf 2056371))) (node (node (lf 86871016292486) (lf 1135014320159031342) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953460911) (lf 8265006135112823734324) (lf 12953460911) (lf 12953460911)) (node (lf 1567320846489067548) (lf 8117288045344570212364) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224522429) (lf 8781695102167609573408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 13423050780) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124059) (lf 806234502782550030) (lf 4094124059) (lf 4094124059)) (node (lf 123710025212065) (lf 720654011073822734) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 999920069864292432) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954585) (lf 136352327729216) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222010417) (lf 1062958375723958342) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835899561) (lf 10738073632) (lf 136904835899561) (lf 136904835899561)) (lf 3227973))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 9372062967922403770396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 696403) (lf 1044909887320621064) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 1044919782925271066) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 1026927930309902400) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136882) (lf 9298167925027583557696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9298167940976811344076) (lf 8781442889593360089100) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358985951) (lf 8191345250811324891172) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 990895282853224602) (lf 95668786282536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 12013830180) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693667) (lf 9445471634152094990350) (lf 7315693667) (lf 7315693667)) (node (lf 3211553) (lf 8781650099156684619868) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 123159664394326) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 135805658841168) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726117) (lf 140748495257636) (lf 15906726117) (lf 15906726117)) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 109964250284060) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304812884109) (lf 1117002670025932840) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108003719927611542) (lf 639588118269378572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 8707601881097975398432) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349897) (lf 1135023667417153620) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 9150593983432754987092) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 8191345237617185357836) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590881) (lf 1044931877553176624) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326807) (lf 15033794656) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 17181892736) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 999877188910710798) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 125906229502117) (lf 900805697581842456) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 630578719991365640) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 130854501072956) (lf 16040943791) (lf 16040943791)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 3211649) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 810742501396086812) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 693629114774667272) (lf 1925339) (lf 1925339)) (node (lf 140753327947952) (lf 129757271130206) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 147336437276676) (lf 107215270019136) (lf 147336437276676) (lf 147336437276676)) (node (lf 855780697969049742) (lf 1026943871886327904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846151899) (lf 5903651734897633214476) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 1062937480238071840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 102264782405656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 891789700019830796) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329633) (lf 129751902421006) (lf 70925010329633) (lf 70925010329633)) (node (lf 3162371) (lf 8781641079862801956934) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 105565599039546) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 1112511165563125808) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760168) (lf 103364428267546) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506491))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 9150449837458353291292) (lf 128104447402121) (lf 128104447402121)) (node (lf 778255) (lf 7305757404690416893960) (lf 778255) (lf 778255)) (node (lf 9224480056518695862450) (lf 8781388854094412939290) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1008913530995081268) (lf 1812127763) (lf 1812127763)) (node (lf 12953460905) (lf 8265006138411358617658) (lf 12953460905) (lf 12953460905)) (node (lf 139103322218715) (lf 8781370831999322030092) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 8191147092427720228900) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001528627387) (lf 1112497969141694478) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709958095008) (lf 8707583856803861233678) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162383) (lf 1153042459476590672) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 14362935382) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 1153057307581481030) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835670185) (lf 129753110380576) (lf 136904835670185) (lf 136904835670185)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (node (lf 19998818338) (lf 837764099294576670) (lf 19998818338) (lf 19998818338)) (node (lf 14765695186) (lf 8560280116893024223240) (lf 14765695186) (lf 14765695186)) (node (lf 16980549813) (lf 8191345245313766752282) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 1135012668542779456) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 1008922878186094676) (lf 134702859460773) (lf 134702859460773)) (node (lf 9298154428528259072156) (lf 8117459182130410602508) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140203773386943) (lf 9445732855025110859812) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 13423149096) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 12617932860) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 8560081961807954444302) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 8707908159957497610334) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 126458870415456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933595545776) (lf 140754065293392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676941) (lf 120958090969136) (lf 15906676941) (lf 15906676941)) (lf 3457383))) (node (node (node (lf 1188972293469052932) (lf 1008892087766876188) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877965025420) (lf 864793394579767354) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120885333) (lf 8707502790911056789516) (lf 8120885333) (lf 8120885333)) (node (lf 9445854497302812360888) (lf 8560081971703559094304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635278472) (lf 1117015862219309152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 9372063005305799114848) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 8560289126291302236172) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 8781650074967428808752) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 87421577519247) (lf 17047060606) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 1112511164086730778) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608643271) (lf 1152999578523009038) (lf 128108608643271) (lf 128108608643271)) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 7084387477402337886232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 6936615357632695353352) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407411994799) (lf 122059079008326) (lf 131407411994799) (lf 131407411994799)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 10604339230) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1135001674567352348) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611405) (lf 7305631303900850290696) (lf 15906611405) (lf 15906611405)) (node (lf 2007267) (lf 140753058660456) (lf 2007267) (lf 2007267))) (node (node (lf 774704907278172292) (lf 125357413204068) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430824) (lf 1144050656337707128) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9224371956933029675162) (lf 8117261023746805940236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 8560280130087163756576) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1044912087350706188) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 6051225688587089690638) (lf 70925010313297) (lf 70925010313297)) (node (lf 3383707) (lf 8781650087062056714310) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884652056) (lf 125356808634426) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 108863664291910) (lf 12819325087) (lf 12819325087)) (node (lf 16712016103) (lf 122056126218266) (lf 16712016103) (lf 16712016103)) (lf 3309885))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 1008916278163537948) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 8117459179931387346952) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8781496940485470027802) (lf 8121131061) (lf 8121131061))) (node (node (lf 945853788618670227) (lf 109964250529850) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 9298167921729048674362) (lf 417827) (lf 417827)) (node (lf 123709890928845) (lf 738667310071709708) (lf 123709890928845) (lf 123709890928845)) (node (lf 9445872513899808129212) (lf 8560181053094384680996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 95668115193886) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 999897533097164814) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 6936714440123032567822) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 1153043558988234832) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079196) (lf 16644636792) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 135804584968272) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943843) (lf 103365099356196) (lf 16040943843) (lf 16040943843)) (lf 3211609))) (node (node (node (lf 11208302727) (lf 109964250251288) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 9150539910550412492830) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8781650052977196253192) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8560289133987883630618) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 116561655914580) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1135030264822464608) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 8781541968785162420236) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 7305757426680649449520) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52228882915343) (lf 136350717116456) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 974928) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644005) (lf 891790796914212878) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375401) (lf 9445804944504986124382) (lf 3375401) (lf 3375401))) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 1044957171353976926) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906480301) (lf 130853695766576) (lf 15906480301) (lf 15906480301)) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 109964250300446) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719375) (lf 1008911881190768704) (lf 3288719375) (lf 3288719375)) (node (lf 8120885273) (lf 87970325725196) (lf 8120885273) (lf 8120885273)) (node (lf 8523849851) (lf 8191201133424225517600) (lf 8523849851) (lf 8523849851))) (node (node (lf 1270031589472165906) (lf 1144037463741677664) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023575) (lf 806232303356608520) (lf 2023575) (lf 2023575)) (node (lf 1144037465621446814) (lf 8781695091172493295628) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249067233) (lf 8781541995173441486908) (lf 17249067233) (lf 17249067233))) (node (node (lf 122606218043535) (lf 13423198254) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 98417028759584) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143526599) (lf 9445723835731228196878) (lf 131407143526599) (lf 131407143526599)) (lf 3375413)) (node (node (lf 1368103) (lf 1008916277895102488) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 87970057289736) (lf 15570903238) (lf 15570903238)) (node (lf 16040960177) (lf 140750776959046) (lf 16040960177) (lf 16040960177)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 1409163) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 9297969746852769595420) (lf 57727112224777) (lf 57727112224777)) (node (lf 663623) (lf 738665111048454152) (lf 663623) (lf 663623)) (node (lf 2023635) (lf 720660608143589402) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 837765197531136046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 8264979113515059462196) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057693) (lf 6493974566855176880140) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 8707863089876363362336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025421) (lf 95667980976156) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 12013649934) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 8707556835206096961550) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 9445777909713082318918) (lf 3260681) (lf 3260681))) (node (node (lf 88521357631641) (lf 139650460008506) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 999907980940656710) (lf 17114325151) (lf 17114325151)) (node (lf 16712016101) (lf 90170691190816) (lf 16712016101) (lf 16712016101)) (lf 3522881))) (node (node (node (lf 303109) (lf 15033983072) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 9371954881531346681884) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 8781541966586139164680) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8560181047596826542106) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 8265096213702441074752) (lf 1466531) (lf 1466531)) (node (lf 123709890863261) (lf 7305703363693911605260) (lf 123709890863261) (lf 123709890863261)) (node (lf 70927023726687) (lf 1044925280483409956) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121508719763613) (lf 136350046027806) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 1153019920428040206) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 8191093037137563779086) (lf 15504007331) (lf 15504007331)) (node (lf 3490077) (lf 1071986461069115472) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 123159530176596) (lf 303139) (lf 303139)) (node (lf 106115557171361) (lf 129754385449040) (lf 106115557171361) (lf 106115557171361)) (node (lf 24428519524) (lf 122056797306916) (lf 24428519524) (lf 24428519524)) (lf 3244381))) (node (node (node (lf 13355835527) (lf 107213927710748) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 7822257249148155150376) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631447) (lf 6051171644292049518604) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 738678305187987488) (lf 974935) (lf 974935))) (node (node (lf 31338296188937) (lf 126457260564582) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564857) (lf 1117019164847833190) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 1044912086343876620) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841345) (lf 8560181059691454447664) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357615247) (lf 12483657786) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 16577790056) (lf 106115557138605) (lf 106115557138605)) (node (lf 1062977070778040484) (lf 8707754993589701623822) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162411)) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (node (lf 21744091220) (lf 1153049059969204328) (lf 21744091220) (lf 21744091220)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999)) (lf 3309933))) (node (node (node (lf 900812293645844612) (lf 878307491728326696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 91277957943850287122137102) (lf 116561655726164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967193) (lf 108861046964236) (lf 8120967193) (lf 8120967193)) (node (lf 16980599019) (lf 8191246169420499304480) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 1135043454868357240) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 1112497968739041288) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051153) (lf 90169483231246) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751809) (lf 999907975236288582) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191210140627843104918) (lf 139649654702126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 98417297195044) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394278) (lf 9445732842930482954254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522869)) (node (node (lf 11342766243) (lf 9150539907251877609496) (lf 11342766243) (lf 11342766243)) (node (lf 127556839325832) (lf 108860778528776) (lf 127556839325832) (lf 127556839325832)) (node (lf 17248919785) (lf 15838576720) (lf 17248919785) (lf 17248919785)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 1679499) (lf 129751499767816) (lf 1679499) (lf 1679499)) (node (lf 130857723297968) (lf 130856648556636) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1171595) (lf 95669055479854) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 136352865026168) (lf 131403519221903) (lf 131403519221903)) (node (lf 16846135515) (lf 129751768203276) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 990879885126402080) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194820755) (lf 1144052856904466556) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639529) (lf 806222408020246540) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 120955809267726) (lf 6510338081) (lf 6510338081)) (node (lf 17249018049) (lf 8191345269503022563398) (lf 17249018049) (lf 17249018049))) (node (node (lf 18144022470681) (lf 125356405981236) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 891811144321777712) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 9445804900524521013262) (lf 57731273498665) (lf 57731273498665)) (lf 3522871))) (node (node (node (lf 1335435) (lf 13087703092) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 92919941079177) (lf 92919941079177)) (node (lf 909383) (lf 8117360100739585015816) (lf 909383) (lf 909383)) (node (lf 1859795) (lf 8117306067439661121562) (lf 1859795) (lf 1859795))) (node (node (lf 95667109314694) (lf 878307492533633076) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766697) (lf 9298167918430513791028) (lf 106114751766697) (lf 106114751766697)) (node (lf 1567320846287667228) (lf 8191075021639542636556) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139104664527069) (lf 9445777888822361391136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384602653) (lf 116558702215196) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341787) (lf 806241099852414990) (lf 4228341787) (lf 4228341787)) (node (lf 141302345490593) (lf 8117288046444081840142) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260685) (lf 1044956066809086032) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454623) (lf 138551351017536) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221944865) (lf 1112518863621029958) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712016073) (lf 120957017227296) (lf 16712016073) (lf 16712016073)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 16912572540) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 6862945487022662680606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 761941) (lf 1062924286098538504) (lf 761941) (lf 761941)) (node (lf 16712114357) (lf 1062934181703188506) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530148) (lf 9371954901322555981888) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265136760400524181660) (lf 7305757406889440149516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358887647) (lf 8560280132286187012132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8117414157133615939724) (lf 98967321215016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 11811577904) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 7305703364793423233038) (lf 7315726437) (lf 7315726437)) (node (lf 3277089) (lf 9445732885811436437596) (lf 3277089) (lf 3277089))) (node (node (lf 1017911383462019235) (lf 136353804124246) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695649) (lf 140746078945331) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980484331) (lf 103365904662576) (lf 16980484331) (lf 16980484331)) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 954848892238331932) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846773498580074636) (lf 837768498280611892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568553853078) (lf 8117206980551277395980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034793) (lf 7305703374689027883040) (lf 8658034793) (lf 8658034793))) (node (node (lf 87971199107208) (lf 1135024766928781398) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466535) (lf 9298185950421209350228) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 8560280119092047478796) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590849) (lf 1062946276331094064) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014166282383) (lf 15302230116) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 98416626106394) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029942616135) (lf 1044913185855504398) (lf 61029942616135) (lf 61029942616135)) (lf 3326251)) (node (node (lf 125906229436549) (lf 837764098891923480) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 8781280757807751200776) (lf 6912925767) (lf 6912925767)) (node (lf 17114718439) (lf 140750105870396) (lf 17114718439) (lf 17114718439)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 864785696924631068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 8191047997842755108872) (lf 1794187) (lf 1794187)) (node (lf 111830139851395718072385586) (lf 130856782774366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 17985282052) (lf 13423181963) (lf 17985282052) (lf 17985282052)) (node (lf 1071961176731410598) (lf 1117015864433901664) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 6936669403027247153164) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 1071944679627030560) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 105563317338136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 1112497969007476748) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 130851414065166) (lf 6510321745) (lf 6510321745)) (node (lf 3252619) (lf 9445723866517553774662) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 13423296570) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 1044933531652653104) (lf 12953575583) (lf 12953575583)) (node (lf 1621361843598311464) (lf 108861986488346) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 9298023790048298139676) (lf 101716705222821) (lf 101716705222821)) (node (lf 909327) (lf 8117414143935113560072) (lf 909327) (lf 909327)) (node (lf 2007157) (lf 7305703371390492999706) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 1135014320561684532) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 954873084648259642) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890977949) (lf 9445453618654073847820) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 8117414159328276348964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638235) (lf 136349911810076) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 98415820800014) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564941984) (lf 8781370833098833657870) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227927) (lf 1044957166320730192) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454617) (lf 15034024032) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241696) (lf 120958292295760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 130852622024736) (lf 16040960235) (lf 16040960235)) (lf 3244369))) (node (node (node (lf 4764917767) (lf 878287699444989976) (lf 4764917767) (lf 4764917767)) (node (lf 19998916654) (lf 7084387480700872769566) (lf 19998916654) (lf 19998916654)) (node (lf 16376307922) (lf 9445723832432693313544) (lf 16376307922) (lf 16376307922)) (node (lf 16443547861) (lf 8560280126788628873242) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571364) (lf 1026937276695609428) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298167940976408625308) (lf 8191246158425383026700) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106302) (lf 8781695104366632828964) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022454287) (lf 123156577386536) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900736126696767516) (lf 13289021510) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7315693605) (lf 8781442890692871716878) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8781695136252470034526) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 136354475212896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545760) (lf 999920075568562268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 122057602613296) (lf 15906676909) (lf 15906676909)) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 1116978478823964700) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 109963646435386) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167513) (lf 8781289767206029213708) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 8781442900588476366880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808427144) (lf 1117015865977405536) (lf 101165808427144) (lf 101165808427144)) (node (lf 2023615) (lf 9372081019704308629600) (lf 2023615) (lf 2023615)) (node (lf 1144037465621479638) (lf 8781650055176219508748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304359002337) (lf 8117459208518689669180) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 105014032031887) (lf 98967723868206) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 806234503990509600) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777095) (lf 8191345238716696985614) (lf 131407277777095) (lf 131407277777095)) (lf 3211569)) (node (node (lf 8412526037914533249156) (lf 9298023787849274884120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 8559928836122088685576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 127556637229126) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 6862999529118679597084) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738445) (lf 8117288043145546956808) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 130857722298476) (lf 2007251) (lf 2007251))) (node (node (lf 918820095354028164) (lf 138550008963196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 167129056133160) (lf 1144052855360962684) (lf 167129056133160) (lf 167129056133160)) (node (lf 1810525) (lf 8707556834106585333772) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 8707854082677108604960) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888236557) (lf 138548666662936) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1071933684510515212) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 7305604285601620901902) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178761) (lf 9445732873716808532038) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516225564) (lf 126456320278586) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 135802974240838) (lf 17114325179) (lf 17114325179)) (node (lf 15638257865) (lf 127553684439066) (lf 15638257865) (lf 15638257865)) (lf 3350935))) (node (node (node (lf 73733) (lf 14228676692) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 1135017067730141212) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698586323) (lf 8191246156226359771144) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 891797393983979546) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 963880284305670208) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 8560027917512914272268) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 8781541981979301953572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 116558836432926) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 1044933529370951694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 7305649321597894688782) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 1062977062656868432) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453079192) (lf 16913072252) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 127555362160720) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846282987) (lf 108862657576996) (lf 16846282987) (lf 16846282987)) (lf 3227993))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 8412724190796216795166) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376054855) (lf 9445732839631948070920) (lf 6376054855) (lf 6376054855)) (node (lf 991351) (lf 8781695098869074690074) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 117661167542358) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098981675319574692) (lf 1144037464077221984) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701855) (lf 9445624755439914237964) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 891809488611885104) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399665309) (lf 2023504) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081079461) (lf 8117459183229922230286) (lf 134706081079461) (lf 134706081079461)) (node (lf 3424553) (lf 8781713156148537688168) (lf 3424553) (lf 3424553))) (node (node (lf 125906229436579) (lf 136354743648356) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 1112518865231642718) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 140749300564016) (lf 139104127590573) (lf 139104127590573)) (lf 3195245))) (node (node (node (lf 110512261243017) (lf 954870333990141982) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449485359) (lf 1116998272247857216) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 90169349013516) (lf 8120967253) (lf 8120967253)) (node (lf 8389615675) (lf 8560136014899087638560) (lf 8389615675) (lf 8389615675))) (node (node (lf 1270046982769180699) (lf 1135032463510175844) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9076653869361316282518) (lf 806234502379896840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144036915530088606) (lf 8781713105571002810380) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17249067201) (lf 8191345264005464424508) (lf 17249067201) (lf 17249067201))) (node (node (lf 122608365592719) (lf 123156980039726) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 806241101328810020) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407143526567) (lf 8560289127390813863950) (lf 131407143526567) (lf 131407143526567)) (lf 3391797)) (node (node (lf 3154452519) (lf 7896161310237346398232) (lf 3154452519) (lf 3154452519)) (node (lf 13490503816) (lf 90169080578056) (lf 13490503816) (lf 13490503816)) (node (lf 17248936169) (lf 14764703824) (lf 17248936169) (lf 17248936169)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 1597612) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 7084387479601361141788) (lf 57727649128457) (lf 57727649128457)) (node (lf 778321) (lf 8117306057544056471560) (lf 778321) (lf 778321)) (node (lf 2023603) (lf 8117288053041151606810) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 878307492130979886) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 9297996781644673400884) (lf 11879702701) (lf 11879702701)) (node (lf 68725718556701) (lf 6936696424625011425292) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 8781650066171335786528) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069837) (lf 98966515908636) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 9530433550) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838113) (lf 6051252710184853962766) (lf 8657838113) (lf 8657838113)) (node (lf 3326217) (lf 8781713137456840015942) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910173) (lf 13423345728) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1112511167039520838) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 96767761055776) (lf 15638241481) (lf 15638241481)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 8486529180390187106332) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698569875) (lf 9445624753240890982408) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 8707755000186771390490) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 963877535526600768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 9298113881832055013440) (lf 1466515) (lf 1466515)) (node (lf 139103322218653) (lf 792710505600253964) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 1062939679261327396) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121508719730829) (lf 138549069316126) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 1153057303823384590) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772442787) (lf 8560027918612425900046) (lf 15772442787) (lf 15772442787)) (node (lf 3440927) (lf 1153051255569743952) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 125358553464916) (lf 319523) (lf 319523)) (node (lf 106115557105825) (lf 129750358917200) (lf 106115557105825) (lf 106115557105825)) (node (lf 24428642413) (lf 127554355527716) (lf 24428642413) (lf 24428642413)) (lf 3277149))) (node (node (node (lf 13355901063) (lf 878300893853155356) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 1008916278968844328) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976533143) (lf 6493893502061884063756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 8117306070738196004896) (lf 2040055) (lf 2040055))) (node (node (lf 2214797321) (lf 136352865214584) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 8265105231896812109908) (lf 1515687) (lf 1515687)) (node (lf 123710025195679) (lf 1062926485121794060) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808609) (lf 8781541988576371720240) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 105014166282395) (lf 12886310976) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 15839158380) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099005867797004452) (lf 8781541969884674048014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195179)) (node (node (lf 99517145063557) (lf 139654620758136) (lf 99517145063557) (lf 99517145063557)) (node (lf 21743960068) (lf 76974940848136) (lf 21743960068) (lf 21743960068)) (node (lf 69826438291503) (lf 122058407919676) (lf 69826438291503) (lf 69826438291503)) (lf 3342701))) (node (node (node (lf 7379454317793297612932) (lf 109964250382376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524477583) (lf 117661167353942) (lf 97318524477583) (lf 97318524477583)) (node (lf 1549291054145634328) (lf 9395896332) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599003) (lf 8560181050895361425440) (lf 16980599003) (lf 16980599003))) (node (node (lf 120407194837147) (lf 1135043458626453624) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 98415418146824) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329693) (lf 96766553096206) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050849) (lf 1044943972181082182) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627843104910) (lf 102266661453876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 990890335318802468) (lf 4228341807) (lf 4228341807)) (node (lf 9076843046387410583718) (lf 8707908115977032499214) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031)) (node (node (lf 11745435815) (lf 8265105198911463276568) (lf 11745435815) (lf 11745435815)) (node (lf 15570903176) (lf 9127460872) (lf 15570903176) (lf 15570903176)) (node (lf 15906709681) (lf 15972810832) (lf 15906709681) (lf 15906709681)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 8486258964412544385052) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 130851011411976) (lf 1794243) (lf 1794243)) (node (lf 140753462198448) (lf 140752253354076) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1269899) (lf 107214464712756) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 138551888281724) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853147) (lf 130851279847436) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 999887084515360800) (lf 16846250171) (lf 16846250171))) (node (node (lf 120409073901723) (lf 85772107743256) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 12013633548) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 122055320911886) (lf 70925010329681) (lf 70925010329681)) (node (lf 17248821441) (lf 8560280150977884684358) (lf 17248821441) (lf 17248821441))) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 98418102501424) (lf 8523341855) (lf 8523341855)) (node (lf 66527500754985) (lf 87971265249306) (lf 66527500754985) (lf 66527500754985)) (lf 3359035))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 581647) (lf 8191147077034557440008) (lf 581647) (lf 581647)) (node (lf 1859763) (lf 8191093043734633545754) (lf 1859763) (lf 1859763))) (node (node (lf 95668115988618) (lf 109964250480692) (lf 95668115988618) (lf 95668115988618)) (node (lf 11879686313) (lf 7822284280641524072506) (lf 11879686313) (lf 11879686313)) (node (lf 12839492374438441811996) (lf 8560009903114404757516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 9445804910420125663264) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 117658213859356) (lf 51131384569869) (lf 51131384569869)) (node (lf 8254873627) (lf 846775145766289422) (lf 8254873627) (lf 8254873627)) (node (lf 141302345474209) (lf 8191075022739054264334) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 1062970465587003472) (lf 3293453) (lf 3293453))) (node (node (lf 106113677893785) (lf 139650862661696) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567473) (lf 1153030368271532102) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712016041) (lf 122056528871456) (lf 16712016041) (lf 16712016041)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034123400) (lf 7822176178857304195102) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 958549) (lf 1152996279988125704) (lf 958549) (lf 958549)) (node (lf 16980549861) (lf 1071941381092147226) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1116998270033264704) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 9298194946625347829824) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976811344028) (lf 8117414146134136815628) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358756543) (lf 8560289139485441769508) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990895282651873420) (lf 102265856147496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 12013928496) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971941) (lf 792711605111881742) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293473) (lf 8781695135152958406748) (lf 3293473) (lf 3293473))) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 140749501890640) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726061) (lf 108863462883376) (lf 15906726061) (lf 15906726061)) (lf 3408231))) (node (node (node (lf 1188972292462395396) (lf 954870333855924252) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877965025444) (lf 864790096044884020) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 9076798001593970114710) (lf 8190993956846249820172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 792721500716531744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101165808427158) (lf 1144031966183538774) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466519) (lf 9150593984532266614870) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 8707854071681992327180) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889394241) (lf 8560280138883256778800) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326799) (lf 16644407416) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 84670381948954) (lf 139100905971869) (lf 139100905971869)) (node (lf 108203214782563847118798886) (lf 1062927584633421838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943)) (node (node (lf 6641602578041397330052) (lf 954857689203769368) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 13288210502) (lf 16040911023) (lf 16040911023)) (lf 3539315)))) (node (node (node (node (lf 1161947396767268868) (lf 10470121500) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1384489) (lf 954857689472204828) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 6493974564656153624584) (lf 1925259) (lf 1925259)) (node (lf 2023669) (lf 129757942218856) (lf 2023669) (lf 2023669))) (node (node (lf 17985404941) (lf 116561320181844) (lf 17985404941) (lf 17985404941)) (node (lf 1450033) (lf 1135030262943416416) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 7305604284502109274124) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 1153009474127659040) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618171440365453450) (lf 13423018008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 98415686582284) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 140747018862606) (lf 8657838173) (lf 8657838173)) (node (lf 3318163) (lf 8560289158177139441734) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 116560715481146) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 891816092325429308) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598295080) (lf 10335420442) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3178813))) (node (node (node (lf 1089541) (lf 1638539) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 9371810766343270563868) (lf 97318121808009) (lf 97318121808009)) (node (lf 22549364817) (lf 8191201120230085984264) (lf 22549364817) (lf 22549364817)) (node (lf 8389599349) (lf 792718202181648410) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 1144021519816441908) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 8412670162993851039802) (lf 434227) (lf 434227)) (node (lf 121510733455517) (lf 6493992581253686394892) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 891802891542118436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682651) (lf 138548935098396) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 135799216144398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668512) (lf 9445453619753585475598) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162395) (lf 1062971565098647632) (lf 3162395) (lf 3162395))) (node (node (lf 864779649745649816) (lf 15302459492) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268019740704) (lf 135804450734160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726115) (lf 140748226822176) (lf 15906726115) (lf 15906726115)) (lf 3293521))) (node (node (node (lf 9597689991) (lf 107213927677976) (lf 9597689991) (lf 9597689991)) (node (lf 19998916642) (lf 8412553054010376405022) (lf 19998916642) (lf 19998916642)) (node (lf 134155184283858) (lf 8560289124092278980616) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 8707854079378573721626) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 1144019867797536832) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 1135023667752697940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 9445777891021384646692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52229017165851) (lf 125355600674856) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126696718364) (lf 655411) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 107598678076773038304280612) (lf 7305757407988951777294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 9445777922907221852254) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933595480224) (lf 1112511168515915868) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16980484301) (lf 127555160834096) (lf 16980484301) (lf 16980484301)) (lf 3211625))) (node (node (node (lf 110512261111943) (lf 878300893987373086) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 1135009372222488634) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 9445372553860781031436) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 7305757417884556427296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 32437673631771) (lf 1135030260728823904) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 806222407751811080) (lf 1368215) (lf 1368215)) (node (lf 1008928926708973726) (lf 9445732841830971326476) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17249067257) (lf 8191246184813662093372) (lf 17249067257) (lf 17249067257))) (node (node (lf 122606218076303) (lf 102266258800686) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 891811143248035872) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777063) (lf 8560280120191559106574) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)) (node (node (lf 8412526040113556504708) (lf 9371810764144247308312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9445372551661757775880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960233) (lf 129755660517446) (lf 16040960233) (lf 16040960233)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 11275427880) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 7084360458003596869660) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480269) (lf 9445453616455050592264) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 6936696432321592819738) (lf 2007219) (lf 2007219))) (node (node (lf 918828891447050372) (lf 139649520590974) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 167130062790702) (lf 1008916279371497518) (lf 167130062790702) (lf 167130062790702)) (node (lf 68725987057749) (lf 9445426597056309575692) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 8781641058972081029152) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477275) (lf 92369446043676) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 1071933685114978316) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 693632413309550606) (lf 70925010313249) (lf 70925010313249)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225560) (lf 136351925076026) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 990900781685899334) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 129752707727386) (lf 15638257833) (lf 15638257833)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 8265096193911231774748) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8117459189826991996954) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 1144021520219095098) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 1008916280579457088) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 8707601870102859120652) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 990882084149657636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638221) (lf 117658348077086) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 1062947927880466446) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 738668409583337486) (lf 15369789603) (lf 15369789603)) (node (lf 3293467) (lf 1071984262045827152) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453062808) (lf 17047289982) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 135805256138832) (lf 141300197744801) (lf 141300197744801)) (node (lf 1126030764565946594) (lf 11006509092) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178845))) (node (node (node (lf 10134610055) (lf 878288799225069596) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 109962706878504) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839052823) (lf 78074720927756) (lf 5839052823) (lf 5839052823)) (node (lf 1040503) (lf 9445777885523826507802) (lf 1040503) (lf 1040503))) (node (node (lf 2214797335) (lf 123158725681248) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123072213014) (lf 1035953272043389028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 990868890010124300) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 8117459201921619902512) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 86441664369572614550765582) (lf 11678351406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 14899634270) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611234) (lf 8191246159524894654478) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3457321) (lf 9445804950002544263272) (lf 3457321) (lf 3457321))) (node (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1071978769118249054) (lf 1728707) (lf 1728707)) (node (lf 139104127393965) (lf 108864268189756) (lf 139104127393965) (lf 139104127393965)) (lf 3244397))) (node (node (node (lf 756688309476966532) (lf 1144021518340046878) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 1135012670757371968) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510256153) (lf 96766418878476) (lf 6510256153) (lf 6510256153)) (node (lf 8523833403) (lf 891800692518862880) (lf 8523833403) (lf 8523833403))) (node (node (lf 1270046982634954770) (lf 1117019164512288870) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1515577) (lf 806241099449761800) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 8781695117560772362300) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7010483411371519295630) (lf 136351119769646) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 846775147242684452) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8707863079980758712334) (lf 131407143297191) (lf 131407143297191)) (lf 3424565)) (node (node (lf 6912548903) (lf 8265096191712208519192) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 96766150443016) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040927409) (lf 14898937936) (lf 16040927409) (lf 16040927409)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 11678081070) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 900822190524940316) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 909393) (lf 8191093033839028895752) (lf 909393) (lf 909393)) (node (lf 2056419) (lf 8191075029336124031002) (lf 2056419) (lf 2056419))) (node (node (lf 1215997190170861574) (lf 109964250431534) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783081) (lf 7822284277342989189172) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846489067604) (lf 7305631306099873546252) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224653533) (lf 9445732852826087604256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 102265050841116) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 806229005224329230) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 6936696425724523053070) (lf 70925010214945) (lf 70925010214945)) (node (lf 3178765) (lf 9445795924111591833670) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356260913) (lf 1044943977214443590) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241449) (lf 103364830920736) (lf 15638241449) (lf 15638241449)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 9150611967044938924060) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043744303020015894674) (lf 990866690986868744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 990876586591518746) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1008911878976176192) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 9298122889031309770816) (lf 1482805) (lf 1482805)) (node (lf 139103053717661) (lf 8191147079233580695564) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 1071946878650286116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 846764701413228684) (lf 139648580960286) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504349) (lf 12013797408) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 8707601871202370748430) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490079) (lf 1153052355081388112) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 135805524607056) (lf 141300197728417) (lf 141300197728417)) (node (lf 200119438647396) (lf 129753378816036) (lf 200119438647396) (lf 200119438647396)) (lf 3342685))) (node (node (node (lf 13356032135) (lf 878307490923020316) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1026930677478359080) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951430) (lf 6936615359831718608908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 8191093047033168429088) (lf 2089207) (lf 2089207))) (node (node (lf 3825410057) (lf 138551888470140) (lf 3825410057) (lf 3825410057)) (node (lf 1515671) (lf 8412679184486756958292) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 1071933684510752780) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808577) (lf 990888681219424304) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606352326811) (lf 1638572) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 15973376110) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820260004) (lf 9445624756539425865742) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244331)) (node (node (lf 125906229469349) (lf 139654889193596) (lf 125906229469349) (lf 125906229469349)) (node (lf 21744091140) (lf 6493884492663606050824) (lf 21744091140) (lf 21744091140)) (node (lf 16040943847) (lf 127555966140476) (lf 16040943847) (lf 16040943847)) (lf 3285391))) (node (node (node (lf 900812294652502150) (lf 1008913530189774888) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221927) (lf 123158725492832) (lf 131403519221927) (lf 131403519221927)) (node (lf 1549304248956272664) (lf 120955675049996) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 8707755003485306273824) (lf 16980598971) (lf 16980598971))) (node (node (lf 102814874558611) (lf 1144050654123114616) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639541) (lf 1044933528968298504) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051105) (lf 103363622961166) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050817) (lf 1062958370958999622) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627843072142) (lf 105565196386356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 1044925280483172388) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266164902) (lf 8781695092272004923406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408183)) (node (node (lf 11342766215) (lf 9150548914451132366872) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 120955406614536) (lf 1679555) (lf 1679555)) (node (lf 17248919729) (lf 17180917840) (lf 17248919729) (lf 17248919729)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 9150341751067296202780) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 140746616209416) (lf 1925315) (lf 1925315)) (node (lf 140753462165680) (lf 127558247841886) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1155085) (lf 102266125246522) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 139651399909502) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 140746884644876) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 1044923081460154400) (lf 16846119099) (lf 16846119099))) (node (node (lf 6862900449933387776138) (lf 11543969816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 891789696731340812) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 127552879132686) (lf 53332689952801) (lf 53332689952801)) (node (lf 9482770506747171569856) (lf 8707854103567829532742) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 999897535378866224) (lf 12953575611) (lf 12953575611)) (node (lf 66527500738601) (lf 96767358402586) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 8486367050803601473564) (lf 97318121824393) (lf 97318121824393)) (node (lf 909407) (lf 8560081958509419560968) (lf 909407) (lf 909407)) (node (lf 1728691) (lf 8560027925209495666714) (lf 1728691) (lf 1728691))) (node (node (lf 783713206178758790) (lf 954870335466537012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460909) (lf 7896071256936496496698) (lf 12953460909) (lf 12953460909)) (node (lf 123709890978005) (lf 8707583855704349605900) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 792723699739787300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020239958042) (lf 123155772080156) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 94905178124558541550665754) (lf 891811142040076302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 8560009904213916385294) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326221) (lf 1071977664975962192) (lf 3326221) (lf 3326221))) (node (node (lf 123705863938201) (lf 14228717652) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862567457) (lf 1153030364848906310) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638012073) (lf 127554087092256) (lf 15638012073) (lf 15638012073)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 17046790270) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 8264898036627138740254) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134155184283858) (lf 8191345235418162102280) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 1153006175592775706) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025317) (lf 9298276011418640646208) (lf 134702591025317) (lf 134702591025317)) (node (lf 9298167940976811278492) (lf 891789697402585100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824415) (lf 8707863092075386617892) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990895282853224588) (lf 105564391079976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311901) (lf 11812134960) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 8191147080333092323342) (lf 7047258149) (lf 7047258149)) (node (lf 3326241) (lf 9445795936206219739228) (lf 3326241) (lf 3326241))) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 140746079264848) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16980484325) (lf 11811815472) (lf 16980484325) (lf 16980484325)) (lf 3424615))) (node (node (node (lf 1188972293469052934) (lf 963877533110681628) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062946280693858444) (lf 1135006073687605300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272597) (lf 8559928838321111941132) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284712) (lf 8117360113933724549152) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165338640520) (lf 1026943873429831776) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564839) (lf 9298276029010826690656) (lf 1564839) (lf 1564839)) (node (lf 140202699612319) (lf 9445723834631716569100) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 8560289146082511536176) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365609119) (lf 16912842876) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 135800021450778) (lf 139100905906333) (lf 139100905906333)) (node (lf 108203214782563847118569510) (lf 1071934784022380558) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457327)) (node (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 6493893499862860808200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114718383) (lf 120959567364166) (lf 17114718383) (lf 17114718383)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1008900885000749084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263921290) (lf 6936696422425988169736) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2056437) (lf 130857453863016) (lf 2056437) (lf 2056437))) (node (node (lf 147336437276676) (lf 123158389948512) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622121) (lf 1135043457082949752) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 693631313797922828) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 8191345248612301635616) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 123155503644696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 1044912086343639052) (lf 12953526441) (lf 12953526441)) (node (lf 6510321697) (lf 5903651735997144842254) (lf 6510321697) (lf 6510321697)) (node (lf 3547567) (lf 8707863110767084290118) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796184) (lf 123157785346106) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 1044938479656304700) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659657) (lf 120956614574106) (lf 128108608659657) (lf 128108608659657)) (lf 3277117))) (node (node (node (lf 872488965) (lf 1638595) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 954873082634993692) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 891787498379329544) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 8117414153830718210074) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 878307492936286266) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 9150539925943575281722) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 7305649320498383061004) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 8117459195324550135844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 139648446742556) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 990890333842407438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589652128) (lf 6493992582353198022670) (lf 140752589652128) (lf 140752589652128)) (node (lf 3195163) (lf 1071978764487606352) (lf 3195163) (lf 3195163))) (node (node (lf 1008894837821505688) (lf 15436677222) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691421857) (lf 122057803939920) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603)) (lf 3342673))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 9150449838557864919070) (lf 103915728511141) (lf 103915728511141)) (node (lf 16376365269) (lf 8707863076682223829000) (lf 16376365269) (lf 16376365269)) (node (lf 16443416757) (lf 9445723842328297963546) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520925874) (lf 1117015866312949856) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 8707754992490189996044) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 8781713118765142343716) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165839) (lf 126455112319016) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 1466448) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 8560136005003482988558) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326245) (lf 8781713150650979549278) (lf 3326245) (lf 3326245))) (node (node (lf 99517145063587) (lf 139653010145376) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 1153042462899437660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16980484269) (lf 129754184122416) (lf 16980484269) (lf 16980484269)) (lf 3309929))) (node (node (node (lf 110511187370117) (lf 878307491057238046) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719399) (lf 109964049088576) (lf 3288719399) (lf 3288719399)) (node (lf 6510272537) (lf 84671790792716) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315186360) (lf 8117414157129253093408) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404224882845128286226) (lf 1135030264486920288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023591) (lf 12013600776) (lf 2023591) (lf 2023591)) (node (lf 1144037465621479582) (lf 8707908114877520871436) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358969537) (lf 8560181066288524214332) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122608365592731) (lf 105564793733166) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 1112497970349654048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608413863) (lf 8781641049076476379150) (lf 128108608413863) (lf 128108608413863)) (lf 3309873)) (node (node (lf 8412526040113757855876) (lf 954873082366558232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128106595147913) (lf 84671522357256) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248936173) (lf 130855172161606) (lf 17248936173) (lf 17248936173)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 9150395794262824747036) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137707148) (lf 7305649318299359805448) (lf 129757137707148) (lf 129757137707148)) (node (lf 2056439) (lf 7305631313796454940698) (lf 2056439) (lf 2056439))) (node (node (lf 918828892453707914) (lf 139651064365182) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 167130062790696) (lf 1026930677881012270) (lf 167130062790696) (lf 167130062790696)) (node (lf 53332555767837) (lf 6051252709085342334988) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 9445723845626832846880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521691) (lf 11544002588) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 9529876494) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 8559982882616152113166) (lf 8657838161) (lf 8657838161)) (node (lf 3227913) (lf 8781695123058330501190) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516209176) (lf 138550948364346) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 1112510067527876678) (lf 17114325167) (lf 17114325167)) (node (lf 128108608430249) (lf 140747824168986) (lf 128108608430249) (lf 128108608430249)) (lf 3440961))) (node (node (node (lf 106501) (lf 15033524320) (lf 106501) (lf 106501)) (node (lf 101716705222793) (lf 9150593952646429409308) (lf 101716705222793) (lf 101716705222793)) (node (lf 14698602707) (lf 8707754990291166740488) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 8191246166121964421146) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080563219) (lf 109964250579008) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 1117002671636545600) (lf 1532083) (lf 1532083)) (node (lf 139103322218701) (lf 8781388846397831544844) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089087) (lf 999889283538616356) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682637) (lf 123155906297886) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 1071955127135223822) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 8117306060842591354894) (lf 15772475619) (lf 15772475619)) (node (lf 3326235) (lf 1153049056546455632) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 129749620490291) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 120957285662756) (lf 1941613) (lf 1941613)) (lf 3195229))) (node (node (node (lf 11208351879) (lf 94568470110236) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 1008900885806055464) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976631495) (lf 5903597691702104670220) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 8781713113267584204826) (lf 974951) (lf 974951))) (node (node (lf 1677910025) (lf 125357748936804) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 1117018065336205412) (lf 1515699) (lf 1515699)) (node (lf 8523603999) (lf 999876089399083020) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841377) (lf 8191246178216592326704) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521357615255) (lf 12081004596) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 15570722920) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 8560181040999756775438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522857)) (node (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 1153057309192093790) (lf 1859779) (lf 1859779)) (node (lf 9298226494919463764140) (lf 12617121852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260781))) (node (node (node (lf 900803497552822404) (lf 107213927809064) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 1144019870012129344) (lf 7449468943) (lf 7449468943)) (node (lf 8120868889) (lf 103363488743436) (lf 8120868889) (lf 8120868889)) (node (lf 17114833147) (lf 8117459193125526880288) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421711769747) (lf 1135033563021803622) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 846775145363636232) (lf 4362543157) (lf 4362543157)) (node (lf 6510338141) (lf 87970459942926) (lf 6510338141) (lf 6510338141)) (node (lf 17249050873) (lf 990900775847329862) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191075032088930599054) (lf 138550143057966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 891811143516471332) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394310) (lf 8781650056275731136526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473717)) (node (node (lf 6912598055) (lf 8412670144302153367576) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 103363220307976) (lf 127556839325832) (lf 127556839325832)) (node (lf 17248936113) (lf 15570108496) (lf 17248936113) (lf 17248936113)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 9297996768450533867548) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 663567) (lf 7305703361494888349704) (lf 663567) (lf 663567)) (node (lf 2056403) (lf 8707583863400931000346) (lf 2056403) (lf 2056403))) (node (node (lf 783713206178758790) (lf 1116999921649516590) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702697) (lf 7896071253637961613364) (lf 11879702697) (lf 11879702697)) (node (lf 1567305453124878364) (lf 720652911562194956) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 141304224653501) (lf 8707908125872637149216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537319477261) (lf 105563585773596) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228358203) (lf 806232303759261710) (lf 4228358203) (lf 4228358203)) (node (lf 141302345490653) (lf 7305631307199385174030) (lf 141302345490653) (lf 141302345490653)) (node (lf 3195149) (lf 9445804931310846591046) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260897) (lf 1112516664597741638) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904835899593) (lf 108862389141536) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 9150620974244193681436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 999873890375827464) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 999883785980477466) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 9150593972437638709312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053652125) (lf 8560081960708442816524) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138711701987074490430) (lf 1153011673150914596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 990879889489084556) (lf 11544100904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860085) (lf 16577200160) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 8560289170271767347292) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 138552693194836) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 130853897093200) (lf 106115288670369) (lf 106115288670369)) (node (lf 200119438647396) (lf 130852890460196) (lf 200119438647396) (lf 200119438647396)) (lf 3318163))) (node (node (node (lf 1122313) (lf 109961632899100) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1035937876733116456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951382) (lf 7305550241306580729868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 8560027928508030550048) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929289) (lf 963886881576763476) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 9150548947436481200212) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 1152998479011381260) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023611969) (lf 999895880608383024) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521357582479) (lf 14228488276) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 17181335680) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008067021611172) (lf 990869989521752078) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260715)) (node (node (lf 99517413499013) (lf 774704908015468568) (lf 99517413499013) (lf 99517413499013)) (node (lf 178127595274244) (lf 7305541231908302716936) (lf 178127595274244) (lf 178127595274244)) (node (lf 17114718443) (lf 129754989428796) (lf 17114718443) (lf 17114718443)) (lf 3482023))) (node (node (node (lf 900812294652502148) (lf 1116999921246863400) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015240155279) (lf 125357748748388) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967087323) (lf 122055186694156) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 8781541979780278698016) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407060603027) (lf 1144050657881211000) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543145) (lf 1112516660436992008) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 108861181181966) (lf 6510338129) (lf 6510338129)) (node (lf 141304224555201) (lf 1071965570347958342) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 13423247412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 1044925281490239524) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 9445777878926756741134) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 15503532199) (lf 9150593950447406153752) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 122054918258696) (lf 1794253) (lf 1794253)) (node (lf 17248886961) (lf 127558113624156) (lf 17248886961) (lf 17248886961)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p26448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x420e27784f50859420620e8e7f0be63e3473d507f84da41f6190824aa0f711fc277504b810641dc1d1904b0fe61dac14a826d014941e66198c391876327623f86c3193941de20d841d1d0239e473f873b0d8639dc83ac47f193b147c2774c119a3e32748308c10a0e7147421650718c8e1ab2830c08120c141be09184a0a0db020c830506b9bda16ec3e987f320d31ea48315067805e40a2832c34d057a09a40f250638a2e10b2825c0832096418602680a0a0bf047c046505d8e4e416e3c987af0859416625d89a2a0af104c20f8d590106024a82ac5bb1e1d414e209808320a304dc049504f8b7639f2826c5df0c09412e38f87d30b7630dc6679049805e022a823c42d052e40643d650458cc21974279504387fe4106330865d09d540fe17186250af140f6019854704321f3e3e783dca07704e40da4e17805e019239dce7d204a3272399c16502da385a0aac7dd0e6502de07980f5016e1cec0aa5039811a40de38e90358fe240ce3969031864203ca817c6c309dd40b62858c62a0570a242f54f97842a3e5a814d01f0115409e12782aaa04b1a4c09283c38b763d8404643b5876a0f0c179502387fa100c810c2bb057200aa80fcf610b75407628585191d1d3e56017821b1f29406e34585baa0331efc3b7501782ca13b280ad015202e13fc2858f42a02f405479484f71e61405628085170a1a3c82809c07900ee0c54072501182be058c1794fbb8a2610b2480c7bf0fb1177e2ef840e91f3031c22f47978cba0e4c3cb46cd8cba1b32474c3170489233615a830b059d23262e581e104c90cae15b832a918b23e446288c90daa2332462c6dd0dc62402389c7f10e2505ee462817b1f7623a20bfc2dd05b205fa3efc7df107d403e29084c6a01b010c805c08b0e3e1fcc38a8062a0131e7c3d450078e4e1e4c3d7432b87220caa802c38d079119ae32d866a8b53196c2d450038fce1c5a337c65b0626168c33750018cb619ba443c8570682221a7ffc7f30fa53ff61c686f3079d3fee05f80e4864f0abc07683269ff30abc193480185ba0b640ba47ff90021ffa462c17b11893fde32d83170cd13fd617483ce9fe706a41e64ff188860f6a3cfc7f30f3d3fbe7d483dc9fcf00dc403cfe7011116a62d488069fdb032c7f5c43108c13fa60458fe787b61c9c3c987a68f331e643cd87fc8eeb1fb43ba478590021e127f2c085010602046518c8902a2315a0ffc59503fd3f8e1848244908f20a441f86dd108d07fe0ff857a9fbb0e247ee4fe1917a0b027e2c65b062e3f127eec1fb053a0a222d0c65b0b4219a24fec65b1f891dee187838d05520f223a8c21d05aa1dec3a8473b85aa27f439d477987263f72387c70f0ef10b0615682c09fbf0ad41ae83070c920b3a3efc8430dc620a23aac7df0ea93f760428fdb856e1a0c199426381020a9c13480810046004415385cb03d6098a3f5c7ed0fd50b4e15a82d29f97021415b8fca9fb31d543ef87ee9faf0ad418382ce9b13172c0f548ed8226362245ecfc90fd105ee0bd88ed0dc622f20bdc6e10dce23220bbc17705d205ea7eac1910e3e3f4e3f987409fa3362408d8dd89c3b0c8470e4fcf8c921aba7e6c5330aa93f2e1c3832a8f931f7c3e447e18cb6190c18686688e231c443f0860a9f931fe43b947978d061b323a9c7970fda1d4a7e3c2070bca15f27e2c63d0cd13f0e0908d849f8318841794fbf8c9a0b427dec11b0226368a47ec2b70cba1a0c31442cd856a0b32168c2b505a123e647c88fd0db223127ddc6e511f13ee60de820a9f6f10c42254fb5890a042235ac15b02ae043415b832d0c2e0bca165c2b505951ac635a860f0d613ece15b867d06613e8615b832a8abf196c7d045598cbe080c29c857887a31564308855e81d7110c68140e381d60b7407143cd87a20b641e64fb18c9615521e0c315048903a6188819f01d10ece1e083b305e53ebe7c685430f9f1e942c4870d8e1a1f3a7d6c08104be105401f80949f573e247c68fa98faa3e9e3f387a09f4b0c3c12289ff85ce0f223d8c3130cdd1d963cf87f30f6109e613c82d50eca27f63f6877e87d70f4c1f549fb8cb6201e18b866e8ecf0c3c18a81b2889f19842ef840f086e138c340845f05d21b32224c4490c26113a1c1c2510129091e32a83830d7e09e440387df0ecd090612082db048d27e64fd89f913fa119c4ff4fa3863219ba7d0c3190cd927ee4f989fb08d227d24f9c46d08e627ca7cfc08301453e7610385330af13e6e31f86669f33032c274839908be187c3664f97806a3e5604582931f271c7c3f9876a9f23020c05080a300f201dc0658395062a3d727c7c7f10eb13e362a1803307b93e2e045870b8e421c2c3d083dc9f13150c2dc4f878fba1eea7c2c54b07b93e0e2a5803907b93e0638687609eff16ac2074f7d8f7e1e920e5c03907ba072c7bdc7a50e9b1efc3a64f79890e18a27bbc7f30eb53dd6245840e9ebf00d47af808a9ee700e41098f71809201927b7c27304911f8e3fc87e29edb0b543b8877b90021dea7b5c22d00f13da63ac87f10e393d9e11a80788e531fc43944f6581be0bca7b1c7f10e593d863ec87bf0e493d7e0e487210e971f9c3a54f5d8cbe07fc1794add87261a0c19749f788e611e423689f68b2f07fc2cb83e50af527de4fb8add1eb7030c22f4f5980b60fb27abc5310ac9075e0e681d70055) (q (ReplayFast.packedGroup 6 0x159c20f873b20de424420e8feb029205b43a38e7d1e0e3c6c78e8e3b0746144c0919055206641d43a28c370f7e1dbc6c547478d2639dc71a81150a321d1a83ac04d1f3d3fae2b3841f0e7641bc399906120ea39f47838c370746144c09180db1fd63eea83ac6931bcd1cee20d841f0e6602042b3868b051a104c39d8137201e355482dd09520a5403e23f900e8e771cec8445057809a00ec03c4747a066416c3a34feb832e1ebc68fc7930e8d1cee3998413083a107c2b3868b08fe1cec6ac8b291ab61a3c68f473b883a1ccc2b3868b0e7605240b681711fd61a3c73e8e3b0a3a04548198741206b1fcc39790309fd7104c6f78e7f1be1275e4eb840e9cff11fc28f86c3098213ac5efc6611fd5275e2d985b10c511cee23f87330102159c39d868f13ae04c4084801320ad275e2b387330e761a3c1d280811c764154052473b9cfe10746f747338ace1ccc81a89d7083e107420d873b20de425c0419091215e42c40b290a720da122c5ef802f01161c9438f87bf0fe61d8438a90a9204a41d471d50a9810638d483f80a7008217cc85b8f04a14f059485a50918d1e1a4478349d79dfa1a4c77b473b8ace1ccc81a841f0e760e8c08f905f0e4a1c7438f87bf0fe21fcc3b7872d0e820a54136906f13ae41dc0a4816d2066144c8188e34a0ef020c052506f9ab21a4c6a95035999e1a4c664473b8e7639da819c3a303251cce2b38733206642246f250339bca107c67f841d20661a3c6f6503382ca37bc73fcc9d1be139e6007801d185f09a40f447338e66275c6638e751df2417c08f83a308521c9438f8d510f7e1fcc3b78741052a09b47cf804d215230ba4ebc41f083639e46aa8ccb0746020c82f811f0e4a1c7c3df87f30ede1d0414a826d1f3e0294026814920de30ca399c733198e39d482f811f07461c9438f87bf0fe61dbc3a0829504da429c73a80831f3e0294026814920de30ba399c733051a107c20e90911cfe356473e8ccf1e360e8c82f871f0fe61d044eb90770a3a05240c94e7f883e107423f87330ace1a2c34789d71652356c68fcd5d0a3e2e9e64e86c309823fb427549d7a12210742b3868b0106367c4eb83a320be1c9438f87bf0fe61dbc3a0829504da2e9c05249d788fe334c668851f193a39fc26347338ace1ccc20f842b1dfa331c73a8d1f1dfd1cce20185670e6642f44eb8efd198e39d468fc68f20be3c0439287bf0fb23e242f98efa93af159c20d8d551e1e42ec3478c331e263eac4eb47339bca4244146841d0e66356473e8ccf1e360e8c04690770e3a05240b687f1206638ea399c5670d1e40d485c87331a3d42e614683a3123e0f343828519124d40d62b3868f083a40d462f8d5b1aba023439287bf0fb23e242f98d56a06b159c347841d08060a3439983a3206a39fc83bcc9d079a09a44ad503599a2023439287bf0ede0a5413680a51cff05b409e4733883a41dc73f8733029240d485c50bb883639e4665811f009a106c73c90bb199542f67888eff084e3be2788c41d08363c4285dc3a3011a1c9438f87bf0fe61dbc3a0829504da2e9c05350b99d023e242f98e7aa16f086c03250b58a4640ba859c6c909dd42c678790251e0542be6698f1d204a3c2a618c5e1081d2f7e5ef8c37204a30c233ec67d065942b61eb8628a15700ec04950a98a06036c0cb50a784e2354284dc1292136024a852d07d213a16ea389c7130eb1428e18883c6a143150c1ee509f89f6128284ecf8f0fa1426e1ff8108a13340d42dd50979e3633448128f08a12b025c01f8264a12709b412445678ace3792848cc79023e367a847c5bb0fae1f743c7908d86420d2a845c7930e4d159e2b38c3b883e33fa5d3c149174d159e2b3841b187605946f44c3b9baa30ec844c41b1bd141be06d818e8e871f743a1506b8ed60a5282ac26d20fe0a54827c7590fe21da281ad0350fa13c563f987b69877159c61d85bb1bd9362e14b821b0be63c5261dc16d0fae1f743c78d9f074630ec08a8d8a98770d2c1908d8a9823003c00e9064974f14640c94567883e107420d906b0ace356c6ac8d551aba353464e86c30b76354c3eb87dd0f7641bc68f852309de122c689811d0a1612822b3cdd501061074835841b182241b42b38c3318722be461d85230d8613bc27884870142015423045679822020c20e841b0ace422478890550fa61fcc3b580a504da0a4c10d89d78be63c322b3c41d083641ac8278083051a3c7c78e8ba70d6216ec3e980a50fe609b430485e50bce1dac2bf89d713ba0a5414981f50ace0de435f87c78f8e1fb44025089883a30440418523014201546f786c309de420e278848720f319842305075a0fe029c02085f300ca086c78a504fa096413c83a8c9d1e1e419c66550759e3a419c669504f9e36419c668504b8106414c00780a09823107c20e906b0836412c0439061209e304461b90790b76420c618504f8836413c83a90550fa61fcc843c7a9210b14642165075a09e41ac83a8ded0b761f5c3ee87bb210a41bc78550859bda16ec84283a30fa61f5c3f987dd0ed61eec14b821b0be63c14837c51320dd421620e8f1b1e1216ec841c513024642063eb8f87094141d682783a3083a41ac8258083082611fc83a8f1f1e3a16ec3e987f30ed61ea414a826d014e007c2ef9082a0eb41d43618deea09f41ac7408e7d209e1f543f387a12101) (ReplayFast.packedGroup 6 0x41846218067079a1ac479d86911345019e20c84231e72019c39ec21b0be63cca38bc2970ed61fcc397875b01eb03d4005824c87c709b41a6c2950ed63ddc125434b830e02bc2b3842508321cf468083e3083205b41a58115024638f21a5c3e302da05241d18419215e1c5c2dd87d30fae1fcc3ee87410ed61e3c3dd834b1402128c1d1834d0c760d2c20c8295052e063c13690750ed24234604476985f20dec0f982ad01a6084c16187730ff21df416a832116c91c5e1d1868f0d263ca471e8a0101e61cb43f88769158a0a5414b826d043641d461e43e38746108c212841910121c5c6af8d670d2616ec3eb87dd0f1e1eec1a584a109ea14546b486c309de122c1f14809824637ca38bc3a301021c5c2458a230832108c0408717091620241d18f270d26288e2dd87d30fae1fcc3ee876b0f1e0a541a5826d063a029c00d810e8e2f41841d184230832289c51184190846289c830868f0d263ca438b8c3c958b17cc7914809a0c210643498c3d0d1e20247944a2787463c9c7228693211d288e2dd87d30fae1fcc3ee876b0f1e1eec1a58a010942145451183211c8d288e1d1832118120a5c10d8a0f8be63902500c3211c79222600e81e89013106438bc5f30e2e3c8a3ecc01d03c91cf68188566830f02bc2b384210832061c2f0cf2119ae40947964187815e159c2128419030e31846af90251ac9061e2b38419015e17841d190950ace106405785e1030e05240b6873d0d2616ec3ec87bf0e4a2e9a39eccd5206e38f20c3c567083202bc2f0880907460a3413481870e7a0f343588a750d1e1a4c794473d828e1c1450546e98f821cf20c3c28d0832108c2f086e920ee09a414388090746061c0a1848b205e4222404c11f024633520c3ca0b1402283c1e381870622277a374cf27204a33722f0ce891d06409464f40af965a362c296856720b6159c2128419015e34021f1c3211a2902be2b38b2d1112362c81884f508320f8c057816d20dd02be08883a308fe02042b38419208a37f434785bb0fa61fcc40486e90d6e13cc8378fb5015e02ac23043e38ace2cb44448d8b051a0f3481883a308fe104c04084190c0a178426f8ac510ba288c20783e30bba289a562c4130102106425d8dfd0d1e232c55e840f07c6177456245e1874611fc14683cd08260204830904520b22174207904d0bc216cc27980a700aa118430984310d5a132282cc3a301c641646228e7f81b6242a6c5c567165a147c73f488989ea109420c828d1b16147c1e6888918c235946908d69023e0e8c48f90598d1e4162444c4f5083236841d1888919b6047c7b0905e9113106427a8d8b0a3e36841d1847f051a22240a4816d21221a3c2dd87d30fb21fcc3df87410e4a417c8199097822a323a444c3cd20ee222408f8c7a9113020c30282691112282c2f084b9081d362e21284210832335c6b08e85023e0e8c6c58f618e4a1c7c3df87f30ede1d0414a819304da052483b4b2d8ace109420c8b2d1a0239fc7b0905a8f1b0d2c0798f630f19416e20c8df89ec3425c81883a3215216ec3e987d70fe61f743b5878f1ec205b420c905aa15f108c20c8dfa9ec33d8404080a4a15310643478dfca12f109420c90a9212e31846b28d211ad21a3c80f905ea153108420c8f311e5a1a3c80f8d8aa12f106423f8da10746422484accdb20be1c943df876f052a09b483b814902da40dc721508987461064844814902da424434785bb0fae1f643ee87bf0f1e1c9482f8c8f022a4232848ccdf206e391a844c3a30846106483b84ef04da422434785bb0fa61fcc83550898bce3cf2596c56708322cb46fc5037822a40dc82f4b2d8ace109420c8b2d1a02108420c8df50b761f5c3ee878f084610648188dfb193a05b482dd06f0746416a837c1151b19416e1a583211b1940c620c8da09b17108420c8cd720be3a125d3d05f18f52cb62b38423084a108420c868b1b16104c5968d8b0d16159c5d38e7f884210646fa4ba78826108c20c8e7f1bf52cb65968d611ace11fc5d34d8b8ace108c2128419206231846b38d21023e362c2f98d62a063108420c903119ae3a1401b83a3023e022c392871f0f7e1fcc3b78741052a09b483b8149031e064c23a8fe6a063108c20c9031193e337464e814902da17cc6478cd9022a150c7c487d10faa1fc43f3872d0f4203c400183dca063108c20c905b193a05240b685f3083200dc04587250e3a1efc3f887d90e5a3e247438e41023e40c282dce8b0746047c82f87250e3a1efc3f8876f0e5a0a541369077029205b48188e44a0ab00dc809c5431f153fbe287849e9fdb02fc8094feb81b600027bec443085a127c78a87a88acf159c6ea4f6184da0a5273fcc9d02e239fa78dc0371e13417404547178436019a034c3c705d2039a033c3a301b60a5c3b687e70e2e0006034800100cd39f62218fe69cef3e242a18fee9c6b00dc26384c1022210fc40340e9817e03a26c5c0371f123d840474c378cc23fb25d1c7f10f391d1e7c485430fb23df41ec474583f60a2a39fc79f0e810cb615b832c8acf159c6f2473b8826020409b905a8e671cb43f8873e8acf1ccc2b3841f083a106c39d906f0e8e1d1484880810d16059405280a100ae01546c5869317462e8478d8c371e39362e0b28b95172e3c247858c37876a0a1c29186c30e0e06cc18c82f28e8f3c0c3498f0e8e8b))) (q (q (ReplayFast.packedGroup 6 0x196c7d14c2f8cb63e6a3d8c65b0f61304632f8f9c821702140854107810a041a086c0850219043e042810e87db0f4c1f643e787a60f9a053c083014d30261e98f5886670adc1994331856e0cc2368c65d0da11b2e32e86ca82130214084443d87aa10f204bc081012d0266040809881230204048466d8cb619b2334c65b0cd1199e32d86668d9f197436740b1857602c2167c2b5059d15ee32f857a8aef197c2bb45798cbe15e22bec65f0af90fa61e983e88a7b0f5c29e41c38572070a2cbc6610b2d028604180a0812b020404a40938102024a5e3c6611eb51176330845c88cb1984232445f8cc2117a231c66108c5186e30d903e8b1b198c2c64bc38f3e1c52500c48314012eee13d8fb8813f020c0ac8fb50362006c05583b1077e027c5dbc27b05e52e9e23f8521202d2e8e01b854b1f152cb6027805105e52b76040841320a12b161ee8fa90b71289e0408413026e42aa38dc7930e3501fe11c807d80fa003c03f4a238d261282024c0491c2d283e06d850f032d1f8e02486be8efb0b5430587e30ef907be11982f283cf07bc00a81e68147020c02b8285014528062408628933300dc7c54993a17a10842118f2e919308ec17947dd8fba047c84b47dd993e046470c47359f021cd23c1c2d50f361e0a397c7f30e5d1f663ec811d024638623ecce83022a38f23dbc1971fa61eda3c6c083091605b43c647d38fa6326c645811719891f4e3e98113024238ba3e9ce6f023638523e3c7150e3f1fcc38f47bf87aa103a3ddc3a91bc51e8601781868f230adc56e478f8f761f743d1478d8212006c05047738d021b323b7c6930b751da63478f428ec300bc10d875b81163e4c14b475997461d6239ec2d905151cee7c982948e4f14fc0f5432f856e0e4419746bf81b6018a2f0c5e1023e04540918c908bc31784092811d1911178665081191c350d2e349834a8acf18742d9857b0bd511864d2899d0db626821f1c5e709dd0e8628a84a0815f0adc19740a587460a52033c567015e159c21284191a02019c2b3842108320a341d083e3014a05940ac8e3f0e76047479043e380ce0e842b3842108320a34052814902ca05647968e3f0e763c843499098814b019c1d080830ace108c2108419209641b405080a50036003c136909b0e4e178423083e31886429460445e19e5a3c842f08e3e87c7159c20c80670742108c39386bf07c5118639e8f250d2211821f1c5670832020c1d080670142003c00d909b014a09b482582950ed61fcc3e983e30e7a16ea1f1c3e30642390a39ec68f0d261cf479446bf81060e8403380a1001e006c84d80a5050e159c20c842308420e9435f84608e7b020c05080550a461b0c84190a68d7f0e741d28fa104da0a3435f873d0b75118604180a100aa2ef479d85230d86429c278848708c11cf61d287d10fa61fc43f987590ed60a4c10d907d141e391a35fc33b068a25644bd82650bce17940ea88c91332264c4a289910caa1afc2c181f50f8e3d5a393c0830142003c00d909b014a09b48258f391e4e39142f0c69321490e860338567084210641d0814902ca056471f8cd7023240e21d0c567215e108420c906d07421c5c2f08bfa8e2f31ec0928df28bc337d46fc8c9d1bfa1a3c8338c7a878706c40d7831107910e868368567083242bc21083a117c230fc62183c3204a30f21e1d06d193a311434783c287430e842b384190842178438b8f2119ae3cb434990668e2f159c1d085e1083242bc041828d0e2e3c9466d808d0e4a1efc3b78791052a0a5c136820d0426029c75d800f003a4194348873c8e2f159c03383a10bc210648578083051a1c9c38b472d801e1f62393c4190d1e1a4c66a8f29011a429c392871d09161efc3f88e3d14021d8439680f48bc3106485784210bc2335c7969067011a1a3c3928f310f7e1dbc14b821b0be63caa2f0c419215e020c1468c9d0bc2336c017808d0e4a1c9c3df87930ede1e9c14a829704da083410980a71d76003c00e83dd0a7e30ba2f0c41901060a342f08717a0ce16ec3e987d70fe61f743b5878f052a0a5c136820d0426029c6088cb08bc3012420c8083051a1a3c66f802f011a1c9438f87bf0fe61dbc38a8f8b00ca0a547b9853f041a09b475f8e79014d0e86033906d0ace1064857871707422f8461e902518850e862b38067215e10648368717084217842b38067215e10648368717073a0e841d28181084a108439e875b176e2eec66d8f3b005e429c046848b0e3a1c7c72187f10fe60c843968715016e08447b8475b8ace10642dd87d50fce1e848338cdf0be63e3466c473d88321d6c3498cdb1e7600bc046871f0be61fcc39e8f328eb7106466a8f29005e023438f85f30fe63c8c39ec715030d1c5e1d2842108321c5c61f8c9d18891c5e21084191bea01241ce83a1074a060421284210832148423f8c9d1e76337c5e38bc320ce00bc046868b06761c9c38e871f0f261fc43f987a70e5a1c541ed8065087e084426280b7025a391a1a5d0810b75061e10d8f70815f10646eb40678ace10646eb8567084210646fa8187015e159c212841906963c946b28e8902460e8c033814902da390c38b83210f191c5e2b38419069610946b280af030e019c0b68e431d120e8c79281230d223cec190841908463ce42128d6507c641d4621873d0e2d019e20c84251aca3a241d18f25051a) (ReplayFast.packedGroup 6 0x37ec2158d0122cb424c83a516397f610746024e0b9bea1074705508d80b64232880c1312201458605f84eca2bf0f4c207515d80b20fa28adc0c320f12496495892308d224928acc00f2129455e28c8190a017010c017900aa2ab24ac2398926a2a700940f55151882604dc04b46a78d521a9c2aa514f87321b3a8a6d14d1a76150c69e514d8a8e152c6bd4709882604ec04c43058ca60c1405a8708a29701cc2d383f894db117c2374a6982720dba531ca6314ea299c19b8a6c94c7298c534833f14c9298e19d834514c5451e0198e43228d452606080bd0055451e0198062a28b00dc045514382721a842625141966a3eac576513f83aa194289ec74b0e61420601b9080a277031c01551398ae20fb289bc409221b197c32e85eaa19b193c1684fe9818a00aa6a1ccb30a9633ba04ec04301392b96338910d0d2e200e3c0880295c318c48664adf8e1e1ff256dc7850fe927e601b8fe88f37107c6a1447180860192237c9f908e21e6c237846b15c11e6e56f847515c911c623b879b08e22b6a265c1171fdd131626283ff099544d61039133872a0a2a898c113011944be01b90faa25b00ec861512b8276095404b501fa03e023a894c12d191140be7b2902e89471a4c25151278f1e128a892c44322470f6c3c7849e9e433c840845121806e0222861c4152185447e0fa8583043d44760f281e90b321f8288dc5e5040e15e23a9c48b021519ee015902104020bca1d6c753075919e633c867b081d44662c08656a22f003c00e81eca22b0a1c0b19076a22709cc12547e787de014c3f344c3882604dc26151118c6a126c34b510f80b23e7a886c6710d752b6636c837907552b5e2f186ce95ab177c3654a618c1a18642254a5f8c92233252ecad514c2297c2c08a5c95ab2b5c2c3858515a92b5e56c858315ad442e33b86cca21311fc2075107806a022a1c1c03f07051dde3aa8776a20b05940d9409f825a027a881c47f09d9440624284c2a1ff147c7ab50fd805e43ee0908088a1f3400c3f1505f826e417a87bcf87093943d67ef81e6a00f05940504f5f82ca06c23a7c5450b7207243a787da9de308647af4eed8d3a1302736c41f1cd907260dc81c89da3401c0454e6d8832106c20e8e6d1de23b446a68eed21e705943fb50f18fee0a0c80883bf04560aaa4ebc3d313ad43be18580e4a1db122c0be4ff180663fc2875c3dd21d31e943d3874d0e3607240048064a1cf09b485450e5807243827bdcf7b0391438e01990e188863fbc3c783daa1bf0dec13c50dd8e36019286dc17101410f7e01c854b07bd43663d18f871fdd435e7f787b50f723d8c7d380f100060f6a86acf151fdd434e830839520e943460b99060a107043484181088f87014c1f587c307d1433e20981310125433617e8664a1970bb414550c9a1563222863c4c70986191c33c862887271a0c1c986caa18b05b483050c384b202527f6cfed00ed3fbe2218feea183080c29c81c29193152c2dc44638196118a3b2c3db0eca11ea114c22911912ede0508bb71f3d42fe0908e7ca17b0a1414382f2a17701346af50b982e242de0b982f2976f0e545db50b5807a01347b550b18efa0932855c16b081e0434342832ca153052405350a588ae10f284dc1d3005542660a680f0a12f015402b82f2a12b00740f55091849a3da4046508f87a63dfa846c05d05e542262d58f75810a3dd2841c3910cf93dc610c8f70a1031c2c044507d84e23a0a833c03b01251df619183250ef9419620a825f007e026282fc41504b2025a81cc64320713d6e01e8f5aa0b3190c167505182ca41b2826c0a3202241b27c5c0370a8e3e2a822c1e503d2154c167503f841a019281cc30d0cd540de1208948a06300940f447c7861a0b3a3e2c159014d1dfe24686288a9b1f143bf854c8f7f1a8c34c8a010f7e18a23d0c7a10f8e4122817c22700e9409601a81b9011e3da47b750178e3a023a368c3930d061b427e9c5330af13f1e050805505e53ed6218845e9f53193c4664f6581c23d927d1c45b019d3e7684580889f37151c1ee4f998c8e1aba7c8c0331f4e3fc27bec03f04a202427adc23500e93d667c082489eaf1b0c275432f8d0e0cba064c0c5019200aa79cc43f07b53c860ad810d065a19f430f860f1e23112c2644e838372092273cc4f7093d39be029802a9c8f1a342dd4e4397860f7271ec54b158938be59680749c37187c83c4e19837a00aa70bc5751f71362e24590b49abf00f4116807493e700bc044499385063e7a3fcc03707b51fde14190768fe7016405347f184e2092a3f6c68307260cb23f3c56b07d5089e113823705e51f9602c80a08d6b021435a47c3809a3e422b3c6170acd1f062858f7c8f67193c225438381020e0a3cdc47913e5195e32b8f568acb195c2b246658ca6199235ec6550d791aee32a86ba857f0ab415f42c3855a0b0a33ec2b70cf91e4e4c984191e211e2e3cd878a8eaf1e6c3ab47098fda1c223b1c7930ec51d3e3c9874e8e6f1e4c39b47498fe61d2239cc7c10e711e063fc87f68eff1fe43e140bb8fce02ea395c7e70f6500363f8800c8c171f9430542d58f020b52384c77f05a902ee39580ba801b1c240064c91810a020c0bb48f98252024c1ff81088cdf1c0c33741ff8cbe07fa2d0c43911f10c5e18b85a09917197c7e3477b8de61dea644c0851f69311632e8f989887)) (q (ReplayFast.packedGroup 6 0x13401e90209f7b3ef47e18d8ea137078c84d5031802640c291bc2b5057207b281fc041207e222291ac08307a601643f2910f081e304427283ec91db047c47650db80aa436a919c65d0cc205942794bb780ae2eda918c27f20ed48be02c87e502be2eda916c65f0cc201641f6522b82b2042a914c11f1bb1489e6d181251b39479e01b81190642479c0474fe984fe058c0534f41883a106c7a04c39a21e09fc13d916b00b201c41f783eb07d201f432f8bc70c4e3d92619c41d083230e227cc4f90a22314a60ac419083630ca609cc150a22304a74ec4f90a223a7230dc54703723dea11bc65f07d901c6887827f0fca38740268239046e3fa403883eb07d2186c0658f5c9fd308dc11c910f04fe09ec3f283d31c3a013404190210f8647dc1f6865f0ab23fa2912c3f100f1488e0f39117053e3e7a910c22b23f9487e0a680f2a43b0aec15b810ca43710743ea52198a0e14747a15217814205a45db5215888627e2909c16d014148460968159241f46b4644477f846201d2247c48f0efd48361ed920ba01210b2904c3ff240f10242eb47c182421f02902cf87213d480e32482cea4030fec1f551ff82ca41da8fec2c503cd47ee02c87e523ee0fb27e3d0111f8d47e62d68578a3ef198406582f2a3eb0dac07c8372a3e70c1c1e551f188221aa409c900e9fd30134041822700e23fa28f7c52703613dee01c8f7a8f331b643cc46bd8dae1af21d5c6e3075547b601986be917b0bf445e4795985e1e52362c5230d8947ae01c8f9aa37f00c47cd4fa380b63e8a7b5c4151ed545d617e91be8ceb00f48ba437f86fe19d28a1c525228544ae209912a9b1705746c5519188264642866c35b23652f7e18590cc93bb030c5ef45a18cc2168218bc63f062d26964ed89a50dc627728f4c48522bd479e8be8724a3cb0abc158824ca3c71a7420884c6a3c3121409684c6a3bf0ea414a51bb807a46ea8eecb2d00ed476e2428133099104ae0ae848b025604227b5c26101291f3e01e8f6a8ac7158c3e74e79888639e28ecc4a9081d475e7c88720a3ab10fc4fc51d380821afa8e8c0090d7d3bc60dc85471de1473e20790ad87aa42b2738c21b1ce23e328e6d0cb02f1472e0a480a0a193004c00b90c88e231c443fa51c984be175a880c03122011db632086668e971d2c3b6510184321d3a197c41322010416082832e9ef73dec1ee507d8426010c0188065a0fa01923fcc43f0ff141f638a8f7720f9437613882489ce343743d34e1d809a264a258c4b1089122f68df88bd15c1386620a809895b30f4c02e8e188f3319c43cc8ad89c2b021470e47d39c2a054473846978ce61a5a2f0c5e10fa5471e3178587238b0c0c33247718f0a1dc28e1d1b90ff5470631b82c087570c04316833b0ce60eac3ccc7990d2946fe31882be859b192416651bd897614ba687c085010634741908d0ea37708b40f451b98eea0b027e4c08523611ffe1c783328f2b008c008903913f607aa35ec67106f21dc47e4870f0ffe1e543fe86bd075613f434b51b79f1e092a8dac6a1098d19d633a86bc9eb30c2432681dd05a10c36321830c87970e2c1e5466d9eb21c921d6c2ff075a0872186c30d0cd946ce3278fd6a3630e3c7d04a5f810a020409e81a7028a102c201830b02720b3c52f864f098146be1e983d522b5401641c883700551bbe18986ef200901a618881a500d123e60ac88f9235b006c05051ab8c82157a362c6c502ce13ba18ac31505e546a62d48c4300e9469e01e82c5046207928d2c03b22ed468e14982ff0529464609d9190a34304c404c519f80ee169c03a519d83723dba8cdc56f1f71466624384eaa32f01640155191807e46428cac03f04b602528c9c3a30246283a8c8c25b0131463e3d5908485970c2c165518d80a601e28c5c59b07a14626141910ea30f190c4665185801e02428c1c0a321e12ade36f8ab69113003c4444f7180623dc28c0c05307d50dde1bb8278a0770eec81d517f82b606b28becf81049945ee09a8255012145e6209813120cd055e0558157021145de09a8090a2eb088c0de81e4a2e7154c2a78628a2e30c2c0734f8580b215c41f545bd83d2079c0df82c90c510af601c8f850f4a3e04480854b0372072c12685bd057a0c743458370a2df10541308096852f0e8c14b516d822e03c28b3c12309fa288a8b1c03307b53fb67f69060a26b104420485c309911f563ea8dfa893b1e3c24e4f9d814206cc02a80570769382e065845e9bc305643f244a189421ef67ce87bc8fab459c64287d51ba210646f7841f1a16016420d8e0b0fca3e7c0b2826d1b5644d428c842d0f521eb43cf9019052a0e8c6f0825b04c236fc7c18e12a26b458c89a83eca2c7137c28c89608fab10646f7841f1a1601648b38c851f3e1f548b1916d1c263eb412c8dbf053e17ec49f82191c1d45b620f8d0b0836382c20c8def22ce32143f281651b561f548b18033158a152c6df80e304a2036c48347d5883e342c8b38c85083237bc5ae803b0f860fbc8968e0f0faa384a3dcc7b91f4e0f62776c47f0a3e3bb28b3d16d22ce301286fd0df049945b6017808b0e3e1ea48b690851b5545b620f8d0b083237bc20d8e0b22d705943f2516982da1f928b3c41b1c16107c68590511b56459628c8f1a8fab150c7d58f8922c61f443ea8f8f1f4e0f740029167083a107c8b28d0aa2cf) (ReplayFast.packedGroup 6 0x1c0048115064209343af815501de05241a687f28d9f1f8c6f2455180663e0c2a5821321d111f638283cc863b000463d4279871a1b3a000c0730e7a486c18e924f213a0c7400082791b350c7e2b0903c84f3463c4e44001a41a00cc84e831d243e0164000856b04f22fbc733427984f23eac73442798106104c1e98059007e4084916845708fe275c22d828703de15442b682c71862443a000c059006615ac22880010a32036c7f68764800342148c884510066176404d87a90f563ddc801872b0a32370c5a18b4701b61afc000847d001201140238249049a0c0c18f8278a43f0c744e3520d863a2fd2854c6850661427618e8dce8ad70fa41f6856b07f536962ba83ec985b0454605c321243d2fbe221850b24190c7618e8c0b17de427218ecc0b17de0c74616921b1f56418c6d38d9d8be636b2616c31d17de1ea4616879f1fe2368a616c31d17de302c8c884130f521e7c8b1843f1ffe16ec20d868b1b3a3694347847f248236b2605cbef1b51301e20c8db297ef06fc29e4bef863a421401987ab20061ea47bb80db0d7e0004004824904da0a3c5f74bf18ac20faa5f7c7af1a3e1eac80180db0a321afc0ca849f808242a218ecbf1063a300c6c38bf2863b0c74842434d84da0d3218ecc03083610643d4879f1eee3c5418e8bf707b60014124826d17fa2fe45ff8513093e1fcc08b816d17dd2fde2218bfc863b1ea47ff85bb08361e7c7bb919117ee10fc1ed8005049a0c7423f8485185a0c846054bf7a322104c3458bf717fe1a3c23f8c072483147c260431d8f523ffc2dd868b063a1ebc68f926106420d045f78413248204c40a484c709ea40ca930d19117ed496e3638688a3a309cc14a45658b061536298854d0ac945b620e8ca89c1b1074642473d98e201cc39e826d17b6421401987a90f56400c7bb8911a3a2092239ed10f0187106463c407380e6371c03980c312221cf470650bd9b0e3af2706cd871b691cf685e8e0d009a1cf47ad50bd8c06383685e87e71c1a455e6fa84211bc942f683a826d216d383683a826d1c1a1f9c85bccef1bed383683a826d1c1a42dc91e8db4a16f41840b8907504da013411a925b1eb515b685e80a70ada42da488c07318f5000e0018f6322d9030e6fc8073818624448ab80731b364984039909c8e7b41d439e80e521970ba48655261809a00ec924907520c209b405f8e0d046a496e072830b24b614fc0f3825b00cd497e20c8d9e8b7f1e9448085bea4b716e456292578fa200147c78248986307ac0148c30a49301dc7ad83f09ef7152c7bd509d9b0e366280ec38b06be0f1a72fc54b0a86397a7f6c4431b911cf616d873c80e701cc4e34fd9868a22f24e4cf831b5d271e20c8dc4929702ac01540739c1a496c924908501a2418483a8fed04da01cc0a4857f00be1ea43d687af0f3e406468f8f8324ae42742cd901d0a52271c4a585930b46468c2a489c91396447c7ec8664a4934924706525b9c1a00ec02690db1fda467c039841900ce496c92ecd871b65496e12d80e5061649662cd81e6a4af0ea428e8194a4ab0ad415c81eaa49b106476bc41b1dad492e20c841b20ea3c341368ceea49300ec026919ea2af030c71e509d8826419c08891569c7b10646f64e0d87e23fb26dec2b505721854312855503d533ce118822305e5244620c8910996702fc1794911818631e20c6c14d2495030e026808307a6030c659803b20ea40843e183ef19e6373c83a804d07a6020c01d90210f860fbc6798da907a238346de8039042a151c4a683dd00e607ec11f830f1f4e24444cf87ab031a10b2679ccf304da38f4677c54319dd38f6136923d1cbd33ce84287a91ffe1e7c7c18f891b7533be84e8005158932ce0618cb3194e32d471e8cef0fce10746794e3d8072151c8c783dc9967030c71e8cb30fce42143d4879f1f06107465b4cb3818638f465990d98a8642143d48fff0b7132ce659924920123e0a71ecc971b0f00e471e40c3818649346c38dcea1af110c08b90d69b0f493483a8fed07de493c8628d9b04da37346c3854324aa3724221811721b20f6292ad1911b860c847c49253a36e1f42927c41b1b9549368308149249a494c8628da90a3242143d487af1b2a3c5468f924f09963802929d24d20c205246d48519210a1ebc68f924f0a5211247009251888626e2927c4132322419c9278ddea49b41d41368fed07de00f492692510f4a24047c48da6a4a3369c8508005213b3e2484e8248a03b141c80e524da10a1ea43d68fff1eee4064926524f822240ca926c5b91f1209242dd824b052a0a4c29f81b7067608340f4825b1bb9030e0618c74a31f3e9c8c740c39906030c3d6842d0a3231c2924d0851949030e01e804d1202493492483ef046a01ec92783e901860fac2b785bb0d16039416c831906220a2c3f9860509be13a4383524f809a49241f7803d249a3e0404183d307d2168401581b71ede33ae20d8ceaa49b1f9c924524b822a40ca143c173050e1fca924c9011f123202923c9010b7146b60b691ad021d491634785baa343045c24f4fb988264682112c28702e6029a0f7c22503dd15b62b68fb88e6b045419091130e6a487a1a6c3a306420d32921c25b23f94906098923f890a042a91ece83213a2322899c7e52266443a7f6c04d00763fb28f4c41323d148ee1d38192a473047c6d04fc38106)))) (q (q (ReplayFast.packedGroup 6 0x17cc80a4c0b91f21ccc7cf8d9120fe376a5eac06711f23c0a1f1c16517aa1fcc2f983e31c092f5603388f90be63c2a5e9d0510fce37a24f2c9e5006e2fbc0b28bd30fe62f545ffc5171e352f562f983e31e8d162e90d8bcd000200dc2c58bd520aa361c5f78f1b1d86106c28b8ec50e7a3b325eac58b00022ffc1e8808704ce258c20d8f490a8e3b1a2c5c0010b16415420d8e07179a00042c59055006e2fbc20c89f9087e3c6c28b8c0b00b241440b283fb17a9302e0338f0522863c622c5c001179a2ffc6058059182e0fec1f58561006e022c4fc8f1b0e4a106c239870d1e92313c10d858a982f48b402c83d300e63f0c8264c0b8832300e20d8f0e97ff00045e6905107f605945e9805917ab3e143f9911b07d52f4e01b8bef08323c1c0458c9d0e3e41a478e4bd1809a01cc8264bcd800200dc045871f0f52107421685191b56000401b808b0e3e1ea421685170a3236740008bcd006e022c3908fa721421c7c3d490851b4d2f36000803701161c7c3d490851b512f2e2138df48cfb04b491f4351870e0d4433e4bb1825a12149154b99974636d25c4c3d7037e00aa5c3c54b0a863ae25a1c1131bea05b46c64a0f827a13124ebc33b052923e609c84c490130c1c179474f9f4e47aa388c6970ce61c42251c03d1ecd08a601f89d683df443c1039132800308a40f7800116863634132c74f11f108a65c48b43045200fc01d81ef101108a60008b4303de2e2411487e5170e099485e8d8708463ab2132d05320c2283c830844304ca1e943d189011f023e1c5cc8dd7023a128a5ccd07704da1f9409a809307fe3a0c7238ead08423afc8538eb6970f07bc0008b4313ae375c11487e520a6418483b826d00ce3b745c38c208697110c5e54229800207bc0b289ed03de2e241a58229101109967c18ff1183108a60f7800116862e241a581630146057c026907504da2e64132822901292e6683a826d009a028c09a80930453408c5a98229216d0d2e0008b89168607bc1a581ef000205944f6434b93ae375c0b2905317320d2c5d88443023a1a4c5e5d1271fe12ec68298df2869730fc61e811d09ee0d2a5ccc0a302c6013418e80730332024c8118b531f8d2e260f78df8970f0c848db879d1fe12d1e290847f21650f8e290847f07c52d0e0f78c7a941f30f475a85511db920264048bfa93db37d42138dfa9013371c2a88db48e5f05945d88baf202108ee0b280a683df0004397823b101207bc007803f200e361c20d8db883df00cc5f781ef20a61da620e8e0283df00cc5f78809083627b4051911520a623e46c3803300be3b045e68bcb1c923f1c16e8fab158a106479f853f1e0607bc02c856b2486117c7798fa10c26187c19086b3132e17cc3b449eda0a645ac20c8de690132024007900713cb106c7044809a0a638043dbc03317dd1d3e007815901411d1e7c1854b0f6d08ee000872f04761d3c3a389ec8eff106c20e8ee88e8f00ec40490510836110c20e87930e8e2f543bf8f4a9013289c8288f408e9f08ec601905108361d3a3bfc3ef0f851d3e20e8f4e847708ec6e7874f0efe016420c8c1e8eff401c20d8c248e9f4454051803b20c2057c20d9051009a2e245c38f6504520c7403a8ee71d5208343a7423b84761dfc4f2800f007e401c7cf826d083620224f2c77f141e016420c8d8713c9283e20d900717fd1dfe20d906102be41d4136804d00764144051911508321dfc3f38b9b173208a23bfcd8700764144026924b0efe48b426b807319de3b12114cf65045201d211dcc03007641840af8b5b0836013482880a3222a2f4c7b282f3063a01d4763820d0476186c7a449ed883a106c619916b18a127960338c1713af096c8bb49c98cc219742784809a47a30723dbc6930b7d1dfe6778bd08e9f00e43a7476587d61f942b7816302be08a47b2807c8e7b059464e472f8e5e00cc39e8bef18f91cf620e8c850002106c20e84190eca334439e805918f11d9663f800102ca1d7e290847f07c61fca39ecccb02ca148423f83e3014d1cbe3978bda8e670564894472f8002414420d8c7e8e33193416746eb9f520b3c32484c489af020c1e9910f0fca058c808867b040e0cbe2d083ec863b0134039803d249201d41e9922d0fca088c7e1901080e700f4070877e800f0e241e4400180e60004003831c82ab46e43c34007800e371a0a6c5bf07b9001e0038da0822b0e94746400782aa2fec6fc85511b6a036c07187331bae0e8c6fa80070e5e37ca003c0e30e66375c6fa83a301b600cc20980070e2a1c643cf874307b610fc08a8d8d090a04c419784c909ea14b437586ff032a135c4f64115829a1cf2003c4131bae37d41d180db00661afc3f180090082001c6c68485026237941e98dd70746020c3af8dfb0ad616848558108800f0454003473381b6464422489c8831b0454605873303191cbe27e916702461eda003c14d00c6063c00387410e5e42623afcf6f209e47420aacda11bf22fec0aa855101c636d406d875f08920d343d187431392375c1d188090ec9272612d8df3088627923b2ca0f1be51d7e01f90cf1b1905565fd81551bf11cf608a818e82ab154439e81551b691cf61a687a31f0e132c6f9434d9fe237ca0aac0db0066104c23f91911bae0e8c08a806702aa1c5438c8fff0f3e1d0c1ed8197087e13d480d84c082ab46446eb80330d7e) (q (ReplayFast.packedGroup 6 0x15fc14682490ea2375c01b808b0e461d0c39090030e4a3e045d191ed001247948f38b65073d1d46117824f0ea240fc8cd86ce8ea3093c5ea81e7056a2d4c85c42ff8ebe2e620c7c113006e022c39187430e42400c3928f8113f2036c8f68feb0882063c0048045008e0bfc858439f823e036c8f68feb031e011402382ff073e1d42535c75f02c63682077c11901dd1d7e2fa921a849300dc045872120061c947c0826d049200248f640ef8642093400580ee8afb15f45fd857d02c6340401b85f50ebe036c806475f88563a2a2bec41f0bfe00dc045871f0f52058c2be808b0e3e1ea42fa842d0a3a1d7a2bed0631a590de635b84610dba1b7c4e5416388aa0de42be90bb02c6302c85a457d88aa0de470e8163006e2e1c5e9416388aa0de483a845504f60de411c804d1fd2058c2ff857d0b163d6c01e80730b36037c92a8b6105e515f601b8ac50a9637021bcc3790bee15f422a8379050647fc0b18037158a150c79b841b1e9915f62fa837988aa29ac8ff857d06f200dc5628543183a3cd2535ca6b15fe093c2be83fb12b92bfe01b816306f215f422a8c1f04da309479a8bbf1782375c2a180b7029a39143498aff1e4d309601b8e771dea02dc729841902b21f9478b4c1f9cee3d5260ec41b1e9529ae2be8379006e2f4a2bec37902c611542ff8f3d08323c7c8b5841b1ea10de622a837923fe443c3c943ad8922103a1bcc163183e30941e28455170e071413d826d03020a3401b829b053e2b1429f85431112401c60e857d07ea2a0452a8a6f03ea0eb41ba837914d61b445434c1d88aa2e1c01b87e5183a05646ee80b7083a3902612c037158a150c20e8f36970f266420e8b86983f17fc0b1841d1bf93076916824f158a14fc9119221056a48ba57fc525013d1d663ac8e8282c7058c57f8037158a305e2a18df695ff058c36984550b6e2bfc70e860097a72f4c5624aff88aa058c60b8aff0506443c8ff8c1495ff1b4c57f4c17806e017c1fd902901162574153871f13361ea4372842c98170fc406f80ba97ab093c91041638bea00dc562845517aa14fc605822f02c61e4a26bc3bb204d058e22a8037245a1f94887815902c609b414d827b03ce0ad47e3922109ae305c20d8e45016e375a26bc41d1bae135c6c64c0b845e401c8ff829b11112f562fa845517aa414461c879297ab2f5422a8c0b0f260a6c8ff4c0b88aa0a6c8874bd5981630746c38bd4983b11548b58c17006e2b142a5841b1d79305e5ff8f2e9817302c1f9895c981700dc562854b08aa45ac213841d1d6d2f5675e84191d652f4e2a585431d952f368248125240a1c8a5cbc01d002a01da466c64d11992d36117803d0495115682a845507c6341a191c3231acd2bfe2db860095fb2bfc57e82f29687423422d83ec93cb152c2a18dba938f049470248f98a7e2b12403c5f50fc515b62b687a48fc7107c38847838a9616fc7c1475f883a360a39ec41d0832356a2b5c41919fd115622a856b0bea1c462158dfa8adb24042dd456b88aa340226bc68f0232407a22ac41f0bea06da222d0211ec90f8e20f8df6873b09f470b434da29a2662192c34512ad0c8e82a841d1af90c7679c914284df123c087424b87de4632108d2151879035601b80d4836f107468541719eca38ba06ac443024a201a05bc321023246dc80b40a98886368a031c4850266131a025d22d172d00060258dcf0152018c0258001006e27e4045841b083a110c38f8dcb1ba237243d4873d20c6374a054c0010096018c4e38059083610740548d9b1b96374402f851901b615ac071890f09be1f92054d055083a37446e687e717e9018e6e3804b87c637e41f180a9016e0004025803701aa455c02c856b0b422fec82489f913321c943908445088611042a08f8120062d345a88df30e6636347cf826d0492092c00481bb064a0c8c031860b01ba035c3c140d5809605941f180a9016e000401b808b0e423e9c5fd834d0a421d7c01b808b0e423e9c1a689f9087e019c814868b11f102de00080a900960f8c6fd8bcb030200dc04d84cd02ca03543f9826d011627e4392871d087e110c5fd890120323d8c5a68b511be616ec14991a3052a14843458211098a23e4088812d1bae363419d839d016d03562118de4815302a44f240bb809a01cc01e905107a648b47e184d68153012c00083e31332152c6da9051009a00f4039831d01be2d3c5a984d717a21e4a025c001006e0f8c025808b0e42400c3928f8101522fec3f186bf1bca0024849910e81530f8c6d0404b8002012c4cc40a59d721f9c756404b87c637e41f1804b0a9636d2025c00113320f8c6d0800107c6012c4f2803701161c947c09019120215042a489f9088611046fd8b4d16a209cc2dd80a50151012e000899907c636844f280010a8600f402683e31bee1f9c11a80370116379439289010b76019c01b808b16a22d344fc844108861c947c090190a82152419a80a904da029c0258421168502a68ef87110495012e01b808b0e4227e422087251f0215042a4853f009610846fa404b82922d4c5a88b4f169a05b40b88d8d0ada0bd416281eb036e0924848826f0efa012c05480d508aa02ea4f2c3e31bf1162e02684a287c700045e6858b243600dc4f2808b13f21064392871f083640a421f8f810f521a2c21684f5092a145c5e983e317aa01642b585a11816) (ReplayFast.packedGroup 6 0xa0c8878b4b88322d2a5e1c41d16b92eee15c82bb07a639ba5c4c48b2359286e515833f14352cfe31b8696941b098470c422b890a4872110c059245a08841158a0c9123048c4484a0da17202822bccfb5099114de29b857880131074038800918f51bae18586ea80c7104403143a19bfa1a2c1d04a09891605b40844559864215624efc4130106433c2428131219123e64ef82cb1411224634984a4910b1924169408f806a023a322c885038e22422acc1b9049901c647c90bb00e23df42ac819920c101c6506804d0c8a01c447c8f7d2176066405048f9967e387490d8db48c8b2cfc038841d1b6a15665dd88f9009a3df41c190b504a2104c32283832176418405f90d3009a00ec1fe82511efa3874041817901ee00ac5c48559217642d447c804d07e23fec1f6830b178e488c30985548c8b484c3228140977708e482b803b009a01d48308ffb0616094492c407180e2107463d4b3f9b0e2cfc47c8e1d1c252cfe6c388f9083a37e2506ce1d00e232124f6c03d064523e6896807118f644b40388e1d1c1923b62138c7e8ac7151c2b14759888631f229ac41d19d5111609088f88177057c05d407180e2414470e853513d901be0378444895f12bc2eb427d9fa204640928d8e80e301c41608e1d182d095e0898d9480e301c460f825704fa0134050816d04a6021c50688ed177509f612b822d007a41d485d8071183e094c2fd832304fe09ec04383f10eb230cc0a38c31122d095e12b804d014205b403890751786021c476813d0536245a12bc27d04ae17ec038907504fe09ec1368c1f1c3a17f42968c11167e2f2c4b0427da0ea09b470e921b04f92f0e12b8c39010e3ef409f8916967f00dc5e18c0a941b436c2fd90bb1c3a0fc407292210b82172491a4759a45a1f9405f8179189e0bca038cc1f0eb201c46124759983e01343ac90bb007a094c1918c4b0bf62cfc5068c4707e21f9490b8c4fa4420b1418885c723e928360439227028e11245064c1187e214b46084c4b8eb217ec20882532176307c0418c4b21b611fc1f880e507a60c2c20785c103cd312e3ac85fb217641d413f8c1f1867020c1f883d30fca02fc0bc85fd090a14b46194c47810e11247de813f141b02a45064c39809a028483a827b183e3874041841108fe1aa471a84df0bf60fc41e983ed23f2103a60ec47f0822147c60e4759a0ea17ec3ac4c118fca104435480631c6a05e420482dd05ca115460891fa9867104420785c31c6930c60909228984b08e41f84c1fa0ea0a6c4ae47599b4e3664136875884fb00dc13e47598eb247aa031c6a900c5307634e8e3484fb09f4605cc0b1b69305e90d8df89817023c5e9cf691d052f2e2899218978704846f94bbf8c2e3f025ddc13d122d28461a28a10973309ac1554b7b96d604845bd4b879f62188c2254b7f919a079233dc22b04420bca1f1c67b07c6341c33dc5fb1651081633d820505e52df60908dd896cb110c6f94b6181b636a2594cb2916b30b0420f8df896530b0468444f989f2311c2828c4a8d6b1ad40844aff8372479a3dec037024a1ef4348909e94d72c9c5948628944710746bb49118d22129247cc1131c99202624384f2900f3a4c08d8e1e8ee32f0c7f8475f87de0fa23a8d20b07b91d363d3871b0d7d115635484110bad0dee30c844685830dec1608163006e11546eb875f0e99115600484551c3a0dec3a8475f823e023c3908fa7182e0f721bdc2c102c600dc1bd875f04fa375c0478725120249142ff8dfc8ebf002429ace1d243509f691c8dd6849309f412442c18b6e058c004875f049e1154160853507e242d23afc999058227923a6ce771d0d0b0601b88f900121154160824f217601340b1922101ca02fc05042c18e9a29ac19a80370ebe0f743d3908b011e044c1608db48ebf152c3a68db486af04cc086835723b51d36535800908aa387401b8ba30116107438f87a920e61d3485a83ef0bfe106478f474d9c3a36fa367d0551a0d0dee403837b006e022c38f87a91a0241cc2ff8d0c86f70dec0b1841f1b410dee0b18cf685830f743d28f810e9a48f40dc81c9029a072c126863705f20b04339837b0ee23fe2322c3f10a6b42ec3f2910f017e09fc07291a7058a0edc91085350aaa183c32291f50afb0ccc1b54323856a0ae40f24281896a1122124c28105e5063e10c81c881df0ad44044009a0aa03bc0048df681df00240779055180103be004803720aa022c392871d0e461c7c20c8f811ec63e1c3d4818f04920c8c367907308361d443af824f0afa0524077457d8fe63c647868eef193a047c2be8f048ebf00dc045841b031e1c84801871d1ec61c947c090550832266429f903f014e05243af80ef9bba381c077816d1b251d7e5ea8b5716b237ac703839f21711d4620e90551c1d1b3e82a81631b4d0e7e02c82210aea2eea191c009006e022c38f87a9083a41541cf9073083e35fc2fb83228afb144c511439fa0aa058c17fc41f1a4d0926004803701161c8480187251f02415420e816304da107c683828312223a820c7c41d20aa10644cc85410a922e8c0b185b71d96397c5bf8b7d1d62106c7628249083e45343f9814902da063c713424997460a0c20f8d3a80131d7c5fd857d14d60bfc3af800904921fcc01b808b0e42400c367400980122f2c2fa8dfa801300dc4cc853f01161c84801816d0292))) (q (q (ReplayFast.packedGroup 6 0x1a7c5dc477d855e1df22ded2550b79102620490c68cff19fc20747b58bc613aa001c14b0a1e110c7f7912300061ed25adcfd513e5130e23f84c296af13446ed4005800a4372251c05309452d567d6836c969700e42a387508a7b06fc2b8853c8ee31dc47b9427584ea3e5a572c1af15ca06c25a2c68d0d26378a53dca79150611a453d408f824a023a5a0c5e7072e1b2a59ec2f9043d2cde009801b00f1005600e801500f12c7e1c4839503652c7636a86db158117a614e830f000d14de6a185430a8e32d20bfc17f0ecd081e2f482070a6d2c160a38752960709843844aef82da13ba3a6cff10066010c3a64ae58622039a4c4c4111dd9260602680a68a73080c29c857a92ef01c41f147778e06166433442c38dc63f6210fc2bf0eee087a060c2fb058502fe05f80c1014125be80a89c1139611a44dc496d8daa268a2d6c379139d14f62d6853c92d711fc7ab8c37193924c67cf83950141246601e909500f522f626c840e900b00f40f4830919e62cb44a5480382360222063c439018e02c23b1c6410cd51cde39b876301e91dd620083ff071a0e1c34446ed80b20faa032c21300c91b0e0028f6e8d3f2d6c34f841d0be22d72032c04300c91aee10a861a8d3f1aec5ad86250c2a0b8c16b86c30afe091434f825f0ab61bb45b98af50a8e08644a646ed8d3e1bb43ba806c84bf0ae415a803f04be07923bac2e305ae15fc12286250c2a0b847d6876b0ab62bbc10d894d0bde151c5c083c916ea0e944a3469f960a1dd4036841f16962c643f981650d3d1dd61368b451f2a2bba361c6c30ddb1bb45a5476b826a45ba376c2e32266107420f8b368d872d6c2f68b568577020c15c82bb07a6465a35dc6bb182d08ae096822a8d7b16ac20891088d7701b4828869f88362d521bfc23f00e90db60388000847b0adc15a825504790a4e4c78981067e2732134c517167108f61dd836882fb413c149406d97860a341b6800100da2f0c0be823d04e22c0a11ec23d163e09a43d4871f011a44c40888c1f163909a611e9085163d08f65e1827102fb01b45e1828d06da0b8c170828912aa09a40be90190f5a1a7c369842d047a0cd45e1828d12aa0adc4b682b512d60b5c28985070d7625bc1b08ffd12ee25e459f880306fd1aee11e876b0e3e01b40c5808d18611a7e5e1828d05c60b8414482d7079e1a7c4b7417d97860a540be869f97861a7c1d4823c8d3f107c59c417d97860a341b6806d05c60b8414482b512d62554134833504ce07148d182950d7a176415b896d06ea1b4c11e817d12e61bc438086fb12f225d44bb86710d7645d43ba880482fb1b4c2ec8bc3056e25b414a8375066a255415a896b05c20b940c585130d3e24640be83670d8625dc4bc863715c91af630186050afe1b4c45e89750dee1bb4380897712f225cc31b86bd057d1a7e14a818912610db61b6921a8abb09741b5436d8bde1a7c5e1828d05c20b5c1e782b7056a2624354836d02222d7c2ae808d0e3e1ea48398b3c8d3f2cf434f871f0f5241cc7dd8bce8d3f15744c4869f17852cd62bd85ea8d3f0a34046910702222dec12e869e964f2e7410a8b7693132f0c59e8b4907460a3459382e105ae0f1c2e78988964f2d245e18b3d051a0b8416b83c70746256a2aec06d160908f620f8b1e80db2f0c146823d00da15746198af78832107c59345d38076189430a82b9056a096c0f681e5046a15522aec03b01020b5c15b82b5009a408c8109067012a209c4119061203a20ac19b80011f5a3dac5ba406d847a30cc01d808117860a3417082d7056e0ad42ae806d009a40847b5882710460f1c627406d847a30cc036841916d901b65e1828d05c60b84144823d0aba30cc16b8af7078e01b4138896f074610945c6406d97860a3417082d70aba08f457b83c7082a00ec04082b9056a0aec59283a3160220ac4c4899b0056174c0368c39133d2c0601d809495ef08f4578c03b1ed516761d1882a8abb08f46198bc3051a00046c38ba1084a2cd211ecbc3051a16742ae8af104c208f45798b0100022bb44a0c271247908f65e1859d0aba2bc4130828d047a000457b423d8b3a2f0c2ae8af104c20b5c171828d047a06e4109828d05c60b840008f7b0512250459a4af195de0b5c1718bc3051a167411e8af116812bde20f8b2095e3084c49f455d96922f0c2ce855d05ae0b8c146823d056e0ad457883a316d6084c4a1833712892bc65e1859d0aba0a3417082d7078e0b8c11e8c51128d157614682e105ae0f1c171823d0c4a185415a8af115e62bdc1d1895b187226244cf85d30ab91a7e17082d7056e0ad41b483710d3e0f3a628c213168116767d68bc3051a0b8c170800105123eb42ce8bc3051a000417082d7078e314415b82b512d625b44b78337083e2c92628c28d05c20b5c1e386210c2a09c41399141163e2c9459b8b33074626242f986ac989f20ac19b84191719312e14680008b3b00fc15a82b904b607940f682e305ae2f0c146859d0489262615b82b512fb25f44c4833f1345311e144894184e2250261cc947038e25f2117c6250c2a0ae415a8251007e08bc2aa81ec98670204619422f84a200fc11749ed84a227b2619c03b177530c620f8b02984b1c7c8434c1f85c20b9415b82bb020e43b490e4bc39786305e20f8b18845f08bc19149ed845a27b2608c411211d2f0e5a28bc31817) (ReplayFast.packedGroup 6 0xa5404e8b5f073605242908139036109a6618803701161c7c3d4841f04d210b2201c403007a08d492a859b0b1610d2271cb23083e2e1221ac7e7086911ce4c38337132d10d657b84351721100e2f685f5080510d62128b2a88071f9c201800115ed100e5ae8b8516f2000491e835984e22caa0f1c4e90732032c366861f08c9074e27187728133272c4e686d5139d01468b8886b06b202641ad834f06ba0c2c877819f075e0ef47df8f5903c6074c201806b00a1100e262864d08960f542408435098e100c84d41d3889202641ac8a0510d643bc1de830b1f7e074c0f186971eb20ebc0cf835b069e0d743fd805108e62182028c2b500f22cdc0288b2d020e36543c5447380d611cc4998833137a26e44c680ed0b3600ac2368935147a26da239c473139640144c7893708d2166c07689c1147a24d2239c46708e621044e1802b018e28f621c8753178d1a5e010801908921a5a51dc07114620f3a344c689215927de173823e92470e2415083ce91270e3436646819f7a28ec63e437b8d023de21acd17101320d644fb8bdf0c9e224c18582b5092e03941d7837b1ec9125e01e8922892b125c24a4a3b98e2045c637480780760242222c445100d27de43589f694630e2c1c4898093ef281404c835913ed281e11687ea940b190c04c830b0cd60ef407249f792c22594239895e9277121424080b0912721ac8b8809906b60d742628bdf06b200f4449892384463642449c09906b60d741a782b51b2a43bc0cf83af1eca0ef433e878b93921e2a3f5c03d111201e23c5c65b0cc2133c5b48bd70fd61e2a418c2ef176d1ff65ee8cbf043232b23fdcc3718711fd6702811b190d1fae3f587f501da249c370892c8feb265c370898e8fd724dc370893a8f1724ac4ca80ed12711e1601b8bee881b100c20685d68eb7015c050471989a2481c27746f3806e1d6a0fcc1ab0e0a0f3a077c40307fa07e204cc30b01de0264165822301cd1a5e802883f08e620c204ccfdf01311836239884081330c2c82c80990d2e313c4ca830b0c1a03bc17383c70356313c239898e8d2f0264185860d01de0b9c1e381ab12460f24369819f0de6126c31a83410ce61a5c3fd87f50fd61e14167864d064e1c642398a47238e294a38cc60d061603bc17383c7033e24e2193c37d064d1bce185860d01de0b9c1e381ab139a224c04ccfa9137e0c2c30680ef05ce0f1c0d281ab1f5213144dc89230616183407782e707921b4c1e3819f189e3ea424c809914a22abc1be80ed068219cc7fc878b0ffa0b3c31586968133248c24c830b0c1a03bc17383c90da60f1c0cf81ab05de313c7d482b50c5a281450385870e320d046e1821504363aac6158b2d007a0b3c51886130c9a27dc37980988e333ea418587191559281e36984990c5a47143f48781131a1a5e1a08696940b291452c837d01da0d043398adb0d2d248e8c3860d01de0c2c17383c7034a06ac7d488619246249a42fc85f10c200aa501ca03140e28f2501ca3b140616045024a3b8b0a161c51d49239ab6248a375c92d125e1b5449540ef8dd618347d480ef079a06ac0d28923207245526adc473125503be18582b501de0bac1da80e4959315fc2bd8a5c88fb06ac23e46eb861636646ad44978dd6125c24d8ad08dd72b2424c8acc8133044437582cb0ea613446bb827d01320744015840509dd356e077838b1b263ea47ef8c3702221bac83b8d9c986f04446ad8c369b3b37cc4e2c41f1a0524f66eb811d1b1924d672586631c9d224e23989d889a30ffc27744cf9126134449e84cf1269134e6f18ddb0a0a375a268c4d109a62712077c30b01dd364e185838901df364c0774d77861635da435c30b1b31218e431886a90d301746d2486390c611cc4344d9b88260e0a6ccc1ab01c936460de81e884fb09f46c88c76946302140408d9104fa3312517c7dd1bad224e4e789c109aa24da24aca2f14661254518460d86161c643064887910e224a6cac65d071a03ba306c30b01ce0c2c167860d054e0b2c8dd81bd01de0ec40724d938c1a0b3a6c8c27d18de047463e4d77859e184c05849c7938e321a51fc5871515281e51f8583140d356e24d84991371350e23488349a770e1c1964cb580ae09ec0534c5188ce20d2627c30b070e0b3c307832c987330dc4938495124530de49689bf092e27320fcc1fd03f1307e2d9840e982f0484892470b80661c2c8244315809a028c03b8079126202fc18a41f983f200aa5c3c59b170d2f3e0418f7e95832b04772821318912b0610a821918452a8e01c912487ef0f4c1fb47b995460cdc560446389be118a0c7c031031d14ee6ef83211c3d129672f8bcf1d3d0eb622187b90949070e01481c30c46187429d83ac979f150c2a38e608fa71f4c68e4bc39bc60c8472a4bb9838e36ea5d0c0331ce12dee39b87da8c37086430d45c38d32170c35191ce96e705840b38cf294cf0564836447188e21c54532c79f237d0d265338a7506922992533c3470686299a56dcadb1ff10b0e2c381c705852b8615a830905e5163e2c78fd28c6318c47f08ae096e3084c10d8dba963b1b7458e4b3f867e2cfa5b6c08523d11f0e2898e9c875748b4917437586ea0eaa3bbc2bb0f85130e29084c28a7b153c29e463b86261dda11ec135047908be7d6822e818318ec0604b4782ce2d1a5b5c00f219d2d7e0368b7096bb)) (q (ReplayFast.packedGroup 6 0x287e1e983f3105d286e508882f1436168c4204a1b9422286c1ea83d322b620d423489f89437005c00f919e942320bc1e983f09417005c00f91a8940f11244198a0588863812318c4430c6118363069004919721744578341119527b60418489183d077e0e881df0055275616e8ff48ebf014c3af49d3943623e619b8345143d0d264358de30692282c50888f893a302142428c10939f112421e49118a2224424e5c317223925361398f94929725344a5811f024631f24e0c6f90ba526f62439172897712248b944a9895212ec84143cb90020f2a154c30f05523ff24dcc6d50ce244424a6d22718e1228616c82db05ae0b7c16e902e913f2284371889e9297252c5be894d1989252e9138c9a809f0214027894a936f122c577499f87160e2483b49978c963eda14ec389053a0f3a4c6c3870791261e8e18b3e930b0d5421a42a3861e0a8c1e44983834a428a1e3c30f05460f1a31dc63f0c75054e076815292f3425c053497585f647024b9c49b1b1d254626c85b8843f18e40e3821e929f166c1f8494d824631da49bc5390af60f5c0154883807239da435c88310d524d629291b48ac708542b143e78cc2197c1f3493395d22bac3718ac29133187c30786871e21220e4418a750daa29ca441c6dd0db22a3a435ca9314ee1b8c5484861860e0c3c0f547fb806643aa3edc67920e10b9e17382d904891ba62728e0a8bb707dc2ed865682a70df47fc81530dd21e223ebc1f3051e08723e8c73302b2006c05347c7874a0a523c5c29b1f3d00561168a07002a2dfc03e4749968a2b8a394c05307de01ea361c6c3145228b436d8a248d871b0c52086df146d1b0e36e86e714711ace49881788d5b09c4677405d80ba15d41f5417d82fa4672355d0f70fad1a5e8a480e488e30864238464d8d86022a318c0370236448a312c03f012512de25b91d88ba70c4c33445b9871a1dca1cac3951965161631b8345057d155e24484ea8a8b0d6c8f944e38c861f1a21ac0f906550336066913a8807452402841fd83fa075a1acc23904950ae609d916e856f004c08442a5883e107463542698966111a0e5c1b90a963e0c3c181cb0f4a0cfc8be425f961a30cc5c8425b82b21fda121c059240108fe34f8b90847b14840b2907a845f160c5dc418f8dba26d204ec28b23fd01b64b989750db625e2002cb4f000a486a032c2fd0c610016312861505c60b5c04e8005047e01b42db85f10bde1a7c2018fad048a2e143348bb304d22de4032857b17223dc438a8749031e14fc21a406580da001411f85f1013a0b5c171824504be01b42db869f000a08fc2f88fad16f202745c28269176617bc16b86150cd20b8c122840300ca01647cf85e5086901960188b8500ca2caa036cb5d047e0274117806d15f63eac5d9422f813a0b5c30a825b0bee19a411f80050c4a1884171823d045e1ab41218557054a0adc2a282b917022dd43478952856f0adc15a89831322258c4ea89d3054e0cfc1ac899e85730adc15a85870a8a26544c289d9067e2dd2152c2b517b22e3c6dd868f12a6261c0e389d484b708fc002809d05c60b5c122825b17160ae431286150549096e16b82e3047e027412280050c4a18542c2825b0f160ae4134855712990ae601f8dbc84b7001411f809d0b0a182416b82e3048a0adc15a821b127e250c4a282b909c6096c6eb8337067e251c37e895289c7189430a855709c62de215cc21b0c4a185403682b9056e251415a89430c42185401f822915ba1acc4a9833f169116167d58af489c715144a643598dc6378a15cc5570a862532152c2690aae36ec2a5894c847f08fc002809d0572106411f869716ba189404e82e3000a30cc2bd861505ae2e145d985f713da19a42ab8b790a8a27444b189d3054a161421a42b98d2e2d74619803b0c4a188430a8b83173a2e442fb89ed00da2e942ab8b77144e45ec2a28b950d562e3434889d4847f0014619809d057208fc2db869f06b108fe61980671866174c11f8425164d08fe14682d705c608fc04d82e1188d0ae6002809d09c60a3401d808105c60b5c5958bb3009a0db48108fad057208fc40b44e38d3e16dc1b68b18800b193458c841f000a0d662128b90800b138c04e864d000a1f4420f82e305c20a341448bb304e20adc7cb8b79007a2eec042888311322d8c1908dd704ba16e45ae40058c9a1f44271864d013a001434f840317660d647ca400589c6193404e800517660d647ca8afa800b027432684e30e522bb43c580048e53412420f87250e52491a271c64d09c61a5c32687d105822d723e8cc31161916e62a180058b721f443ed8f8f21160014045478b85c60b8416b82e50a862bf2394c5431665193632686970e52302c00047298c9a1a5c5ae8b0d05822e1234bc5b70be21a7c5c2464d9896162e2db869f169d0ae62db869f05720ad4106821516f200f46c481e4886b25444a785811299100e34f8afa84d32dc417182e105ae0b9457e821515e5097e312861504be156a04ec5f50bda17cc201809d16ba2d3c134858b083e361c03686210c2a2ce459084350a222cbc209813723221ab4807458b8836107c59844359b0e10b43d48fff1c8e16ec347841f16422cbc8c88b2484d317b42fa8000813b2d740008269170a2c345e28afb165600bc82487250e3a240480c8729205210a4723868f175e2eac6eb835923be) (ReplayFast.packedGroup 6 0x226a093c21f10de231c06088a305fa18dc0aa885c8183087c81c88c7024e22ec060889a824f0f541eb80b3043e233c0a988fd2072231c08986e1117e04ac42e83d309ba078c5e3886f024e060c4274153843e02d481c88c702261b8445f812b080a0ff432784c90a5d04ae10f80b3119e04ac45c88c70c8221fa095c3d5096a113205ac27902a610141fe83130256112c0d484c9043a03b40c280b481db02cc42440b5875e0cd40d48027089606ac20281a302120c4c32d801f0c82033c17981f11fb6209c81c8027080a042405a886d10b6229c0768972816b0abc013840502120afc166849b10a621cc05a88de859b363c0768812857f0abc42a884b10ce02d61be82fb016a25d432c8f6c843b06a4013801707fa024c20281a3021213d413e83008257054c059840507aa0f4c09582e905c20e341c58387043a0ebc47888b510ea13bc3218465115a239419f8b56830b1854335412b859a054c18983c9057e04ac1af8153004e0afc0148017003e0614182866f10bd0c161e984991bce10646f942bf880a0ff409c84c68257054c09581a5111e213415f847511190afe1ea8446825702cc0a9812b20720dc2095c027112e04ac15f42cd8776054c18980b3080a0ff401382a7059a0c140cd88970fda043c3b184c102890c1620283fd098e0c143f68896860b1014013810d04fa216213cc21f1055054e10f81531055049e10f886f115e19cc42e88cb064e03b43c48739024e124c24d84491171054e08988410dc202cc0148017003e009c80281130dc20c040888181080a009c0d181ab0212204c424880b02a60afc4134153816a0e34157867306820df419381530f0e1334182827915ae179c41e81f7103d0c060c281a9101d0be61c38307069e0f2215fc38d1fb505560aa8326816702cc422863502250876203840505d60e1c34440c187aa1eca059c22f0cde237423c88d7045e19bc059844b11a102ce08986d7045e0c4c32a83d507a623543d8857f0b22169446c887b03ea40e445282ad05f2071c10e88d320f246bc23180b310a221c406083851ed908760e382f903ea044c36b88d50c6619c421783010e1e1d5c23582bf043a214419a828d08f90c0629886550f96182c2ed82ad055e227445288b105420d3c003422f843e219445b421f8226087c35b86d911d6219446e421f8736044c4618903045e23ec1fb88f3043e15fc2c0857706ad087e4618903022608bc442839b11f60c041fb88f306aa190447183d507a6087c2f385550ab61f2c3ab846907e223842d387b306ce22ac0e387d6843f230c4818113045e22141cd88fb06020fdc47983550c82238c1ea83d3072622cc23483f307e2238402f85930b4e1ecc1ab8367043e22aa2aac5d90bce178c2ad835703ee195a1fbc113073608bc1aa83d3129d08be461822f11ba167c1fb444b87aa112a117c8c3045e168c46e422f9186240c2aa88f70fc223742d488ab11e600a400b888103d608ba2aac5910aed087e2c181f5066e087a23cc555062e166423c45558b961552461c9851186044a1fbca0b07ed1136327844c91d723ac37186dd1205261e32e8677000a42b2095c12b0f2d15561eb863f0b3215524c2c865105d235e46b886587a6168c1f8464187aa0f4c43244478c82111a225c641089523fe1fe8017146e025415383cc87130e2414448f589c21e5a2bbc3d707a615da477c5a3105d221644288fb0dce23ba134c64704d123ae47f86d911f5236e2d3882e91871b8c420489f80ea0fca44dc4691171221637186e511d521fe23488ba8aef178c2bb487985b627fa432c4dd08b9161632e867721590bde17b85848ff30aa418789230bd518d636a88408ab7227c44d436786ce220223cc3d70052005c88e863f0ab50d5e1ab88f686cf21e4371887e86af23d437188c286ab22dc46d86e311b90b4e3f6907a8227044c40d429d861e0a720c4c3d507a6210423c846d1016456c41a41858052005c00f80272009044e0c28c8705a610141fe8027022627e421f8357140a27e2089cd97228a1c847d387f90312044c1698865066a203c419836706c60d7c1aa8845104620ac413863505ee261a432c185140e124c09f8a0510c9167620291af09e50b4e6fe82d307a61674400c41f1ab9167620c8dfc8797107c67b42d3940e37f41e98a39140e378c169859d1ba50b4e00f878a830b06146fe42cd87fa005c04a42998c9e0b4a0c4ca071b59061650d8dd3002e430c50d8dd307fa0e0c50d8dd30532281c1fe8017012a024c12a8de3030a10d41668827105615141e58823219e0cfc3588844830b204c5038a1b1ba628f41fe8017012a09546f18093100220ac0c2818910160b2c411480187fa005c15380948313204c0148017003e009c0c48345200a46f442242cd87fa005c0498435104e0cec19b884510461ac4166813110010a661fe8017003e02847cf809501260e0c14c898504aa20ac4138de306760cdc4228885104528f650383d3147310647404a1b940e286c6d64a258cbe0bac177865d2055286e5128de3143620ac51bc3fd002e02541af80929437286c1468609144a378c1fe8017012a024c8ca882f06ce0d8c8c585a70b462114411883b102e0b0c4204a25851a281c19a859c9437281c1468a1b002e3daa2cec3cd0b39286e1e6859d1bc5281e00b8a1b15ba281a50dcc871436))))) (q (q (q (ReplayFast.packedGroup 6 0x10646fb4187830e10541b1841907c23eb40a081c387ea40dc2d48c410b4630820a0c083009a41d4830803b20ce0a1407d814120a2057c0e1802b087602c20c3c41508320f841308b0107ea061c1208a550b52156c62085a38d7630620c3c76b0bde16ac20c81870b45177e6408c750bb71aec63945b3883231ea2d7d0d7192516a65b88ee104323a9a2d3cb710ff916961b1837f13790e8620c8d00830f37cc20c8dc720ca044420c80331bee061c2d287150a7e3c540c283a11b4116960198e43030d156e7718c210ab632ea2d1c41917f62d5463d44f183c613c2102c20512f112465e8861717a20d8c828861914ce12422cfc25d08a916762118c848b33004c8a9444f8b5e113a0c4c189126d16165f1807118d5160e00990828aef0d144bf456395ba004c209912b090a3c822afc8990659156e20a8b008aab14ac4d5454582523df229cc7a90f3e0b42298c7ed0215141e0e58e3089df44ac82f8dde89bb00045f244b78276419a25ac51324bd126e09a8a0c812700ec20a8f6b0282024a204c40917e51266444922488f30fd44a44475883e3422236c41f19f50a5e80c829685a3150c168446998461aec60d446387fe1b240b384f2889f1224180444d891216cc180444b8bda35b2223c5f90a5d10be041835506d9103e28e850719d910260388cf8880f0004684440596d6264a1c0d25f01c6036c1f9890c86cf141c0c6428b8702374c1d38dc2840300ec04090d1009a41d4145874505b608041b380748807108c60243fda0c241d486991cc87ef104c040832687c70bc4175817513910f1e51883c687af14742838ec887ab0954097880687a70db469e400d801a08721c2c9e507a20fd44d6438187461eea14ec29d079e0e2c83b41df9ef20c0200bc01703bd013e00b804e86ff005c4f6437d802e1f6a0fec01703f90dee00b84b68193005c0644205802e08121b8c0170805033600b80cc86cf005c34b4363802e2f3a1b0c01721110d5e00b88bc80df005c0374355802e1af2035c01700d50d0e00b8fc2867b005c33c4327802e4422188c01715a90c3600b8f74860b005c2ef4303802e113a180c017081d075e00b81d68057005c01542fd89ce02ca17dc481090645cc90442f78f863a5a172c71f1eee193216ad2151d210b361668e6685a3110c1ec42cda42a3262161d2151cb50afe89383d8856b14e42f542b3883e348a158c01722f2434c026803b20c2028c0408fad0d7a05e416e80bf0bda0dfa157c01720c210545e780fb20cd0ab63438330854f00e42b142818886142c891427984aa1c22134d0b912f1087e23f90fe843b06e486f8e82841306fc0f642038846367a0bec273042605f2006c2b1056600320fac6d90dba27620ecc3211c49071e19f833d1259062600b8203041200aa089c017072e0812059c0170ee619fc3664065868a18dc17b8adf0d2900a63ec8dd6804f04bc506401f861e0f1c0ec89f6802f261400f8017105d007e0598026802f0f4c1f88017003e0fcc8cf91af0051009e013811300ca1bdc10e40299082350c4194027804e0624415802910710626032863d1072009c41580650dbe261c42440298dce2102013c0650dfa019400280270c8e161442481c7005220e2059c06507aa09a2014c06507aa09a4013c8330052005c00f8027016607d480280650cee19741eb83d5000a18a431e81888167212405981c7107207d64c2884100ca11dc40d880b054e0d8423e41c78226019436d884111de04aa059c0650052005c00f80270dfe1be43064065908a02cc10f8017003e287c03a807900be46bc14080650e021c0c13c85a3061a157c31582af18a221f447388a9117e07d42c181c705590abe10f8017003e287c03a807900ca168c8d58832855b0d1459e406580ca2102140c21f002e007c50f8079107a0f4c2c983f080cb019410f8a1f0052009c00b801f200a01d48d7846d1069019610f8017003e287c059807907a61c144a783f10afe164c140882b01661b4c422862d238a1fbc3aa8303043e005c00f8a1f00ea017c41d883d10360194161911f101e208c0e28363059501961a386d30c5a19943f4878107aa1bc442489b9106601943d988228503087c40b42798c7e005c00f807900ea167c2af422f84e609dc6a2422b85ba0bb4122421f91b6284210ec029002e007c01381892009030617280c083f30d0c47c41f1827224d20f1c65d06f5061620a91c8830700dc1ee4155833615120a9c0bd1aed04ae31e89c0824f1bd44a840ed886e1ba2037c2b5100901ae035806e81830b745a140b988021022001c117000502d628f896a813f08ac04f40b3908a044c06080b30052005c00f802710821b8480240b3817202d407683110a5a02cc1538ffd03f20e2c2ce40b3817202d40768311105e0f4c8a5802907e20fcc47f857f1476253c059801703d221241c68ffd0bea0f8c365860f05a2049a076c82f017202d400b801f07a603b4154889e824f31cc3228876818302e4337882e817308bc089821f016a231c37088bf0a5a087c08988c70dc222fc06088a305fa0ab405988cf09ba138445d886f017222bc339833f024d02e605c821f118e194c08980b3119e0f5c1ea868311fa0e4c5a085d90bc6156c1ab838103ee0b543e4911908d2230432588b8824f087c05988cf0226231c37088bf09ba22ec27081270502) (q (ReplayFast.packedGroup 6 0x48e3f3804d010641b40e48f9e804f007c0388027006b0ac40a040278522126c148803502461f9c00f8083004e41441aa91070e423e9c7cd82d4804f0a4401a801f0246009c88387211f4e3e6c14b42cd8d66028214bc7e7059a0134041906d1f3e072414b8634859b106c728429782360a020e4cc1101da0722148c123003e1f9c14886bb19010a460388c74839344e488d83ec8247048c92f849b0072007c091925f004e02a46468029085e19646644123803e013405490511f3e09b408b81231f2e17b40bbc41b1e19048e0388dc4822f02a463c4027803e01c4054802702da41dc13681230fce045c2ef412384da31e408bcbd3220d009e013801f0386045c3f381230c6a00e42898c170fce1902091c0391f363e9c3d58f8b08363eec6704117803e070c01381170152048c0a7c41b1e05048e2898039182d045e05480298836332a013c01f0386299c038925f0fce00a40b6907704da0b3401382d51949009e7cb80268053299c92f87e70cca3e2c16a40278d76326200fc117004e176c0408355029e045c2ed80270c9a1f9c00f808106aa048c6b1401f8c9a1f9c08b802713a20a5c2ed808106aa0a4401c803b1606375c8968547003e35846a28215039244f4616401f87b619343f38117004e274414b85db01020d5414881771822120c01d8b0301020d54896814b0a8e375c19880291dbe0e8c10a83211496290c526801f14910a4601c803b1606375c8968d151c5a39041d18547042a09c40e4874b05210d9e66c866319bd053e69a84291d6d048e2148f2a805330b43a78730804f009c08b8df2804f0d9c01d8297022e0f6c0138029024638840018d34805304445068028824700e48708296804f0d9c8968415052e045c01383611bae048c2c68d351d4e3adc0a784fd20661d0478a8e788b1b0a5c08b8367004e375c09190e486cf045c32687e706ce3ad466a8f8b1e450d9e14b81170c9a1f9c1b390bf19b10d9e14b811706ce163473e8cb086cf045c1b3458d8a8e420408b8c7a86cf048463d4297822e0f6c6d041178c9a1f9c1ed858d010244b401d841f022e274458183550cde0a5c6a48d171a9e0d9c6b942978ce60a5c69c8d1106ce34c214bc0391f36085420d87a5052e376a337c41b1a49045e20f864d0b1a1f9c1ed866f022e36ec6b680390cf2196468b46798fce36ec01c80271a9e048c140411787b6163420f866f0cf214645a5842d1a6e34443d4811721a919e620a8361083634e46b586778a262d2a339c41b1a8d19be68d8d2300722fba335d0c107d9199620d8ca28cb3144c08b91248caf0a2c48f449b8a3218fa013c03b004d0f6e2ed84150076419c088849b144e44b432687e70bde0f6c6da86559b8e1aec6fb43db87b6194e20f8cf887b70f6c329841f0d7635b2329c03905010f6e01c8dc31fda374c1ed87a31f0e24446e4464d815237940548c3a8c8f374c76e87bd1dbd190e7918f370f7a3caa2edc58d0bb61f9c2f886430c8b36d43f38f8b1bed190e6588cd90d7632ea2c6c41f0bb61f9c2c685ef0c862ffc6bf46439f162ffc6a0458d883e176c3f38c6718b2151c8f587a50e1a17c42f78c5b18da08542c64641883633a231fd05d220d18d620d8f3e8c5b107c62a46198bee31b22edc5ed0152176c05485b3015218363068617883e34ca306d145006e1c847d38f9b0c17107c6ab45db9d5a331c7c58efa8b67107c62f45a988363c4a2d1c14504fa203228ac41b083e355224ac6330f31119e2ed8c8088bb00dc05b445384ba47f21d0c33d1f9d070e208848506c502a62f880a88327142491d407f9eca01fa0c6c13d101902a60548fad032616ca054c0a9082210940c6848506c20d8c1d0418d8832371c1f08419031a070a1d0c419084235820e1c5ed038506362128411032610642d583a10102289c01d83271606375c1588d211a2a3584281818c8563289c15843a1883232c42f685a28327064c1d04343823236320c9c45d092a02a4208841907c201341b1906d20a2028c240815f08ca064c1a180730bde2f443978bc90cb617b42298bb50cc6270a0c9c5ed083245143908fa7032637da22ec45d074310941d0445d87c217b41f88515092a02a42088087083201341b1842f0902121422e860b068616a42f78a2f022a0f342968fe71566119c55a460b88423ada2d4c41106c6120c24085ab0d5209742cf85ef22e6182c2d44515a20e1c847d391eb083217b46fb44958832371c20c8bfb083217b43d08df6855f2d4c5a78628852b059c859428589f6337a0a0c2af012600ec24d841502820d8a054c5ed0151084640190fb1b09064e8f58db4815302a42f884191b8d02a621280a8830f048489787250e4640643a183a9052a439c0c940a9850a106468080a90bde16dc0c3841907c20fc43d086170c1a414480a8527135502a62db81870832340420c80a90f420842054c5ef000a106424a8df3010e1064054449597a24144330865b14c2149c4b740a987c20fc42978449092a02a46fe449584ba173c0a384948153112453e8a790a2a02a230bcf8b183118367c5860d1d7e3ad472c912f024214541d48f608c1b3e2c69a460b8bce3e7a2d4c2df0cb62f2489b892310d5139e2f384e71301061e1d0818720b5045608a8dd68b471aec66c41158516045473241878be2061c2d9455b92a6250c19f8944850b) (ReplayFast.packedGroup 6 0x168a26dc5f1003e17bc33981b5035a19dc27184db241240c448b827d021a23d433c44db8be2007c2f786730ba2136c13e808502ba056c84787730cf307d44e38de28cef007c2f885ef0ce606d40d681e709b609f40ae852689b717442f7880d211e136c2934673879a252c0a3891f122a24a4406828b0ce60e8449683451236138c49586e30b0e3a8a1d0c5cf0b9a0e840f346739b86303c10d8e728cdf042408582f90b3119961868526822f0fec02e81168ae315342b846619bae106c6ed46598022008c0f4461b889205142f78237003e195407f92092062043c3f68719202a163430d8e1081ff02142d585d1002e03fc8af4655810a001429e85ab03ce19442e8848f22bd19365168a2b0daa28a2046cdd71bc6145c21687a90e3e023463b46458a22141420f8d6a8a9b274c5098a19067628520fbc1f70a99190e4a28375128d19064ca89d9067626820fac9a503ea25b44d0463f846e00140d684f305f2122431444d593b624e426a89c288972454494891d125624b44978587089518d648e892b125a0dd448f461b94ae28fc54445db951a2a2c3718a708b2f014c2f18c4507d913ce22b848707da178c2794435963e17bc00f853d0b5610d43bd819b0bd61c642cb84cf202a0a4c6ed4435836610d41cc85da8913122492d45df885a1ea438f808d083e31720e9c5e303a60fb20e4c5e30391176e17b8570848326cc4d886d5136907666f181d9048116364998b1d15ce1b6455f42378cc208da2c4c651091d15c62a38de28ac348b4512454786f226921ebc3d71bad126e239849b067e2aec4f5846b1579126e4f38a9d08d62a7a239caa513d211ac55342bb85762f42238c4710f722ac2238c471068a0cfc554447195320cec550446981463f1a22acddb1bc614142d643d79bb6378c28289aa866f190c66c42f792fa11cc19d834512f50a16179826187f60172120c91b038e24720ecc24103b2339a120c1250232393a10cc9d3142e285450c83751425085666a828519ad076608e8c948247420420d8cec822f47dc016d08d07d1009e5e582f6803f17b400f8db5003e17c432a401f8bda02a400f81231b65007e2f68027022e16ac04083550246007c13085ef0e121154016853f0ed6106c72e83d70ea1007e091801f17e6048c0138081082a423c2d5811716da0ab400f85f104820d546d78b710836376c0ec89448247007c09185f117ea1aec6004123803e17c412082150432048a10ac0270102045c00f85f104820d5419b82130245045e0548117042a36ca217c687065908562178653022f007c054811717f2045c01384690bda17bc05482151e163c145a5851d0bb508562ed8deb1f7629943d441418d4a18a208bc117003e2ff400f802708d217b408b85ef02823dac0168c010a8e1d4420f851117d9050600f802708d2126c2db869f022e17c413085ed082a16ac0408301090e11342f7922d0ed6090c0a085610ae2163431486a5241214fc21687ad0e1a300410a85888283144c60941178bda17bc08b8dff0bbe00c4238854702821d422efc027082a11a4130849b022e17c400f8ac11bfe16ac0408301090e11342db869f245a090c2b085710c521a94904853f0b1229943e6449b803e126c2f785ed09f2106c5a58c4c8bb71dac92f449b804e11a42f785ed09361dac20d8f431e7e3a3c28e8b4a8937009c234876b004e11a42f785ed003e14ac2f882410bde1f0c2f8803104c2126c1098a5689371d442a38dcc88d311a424d80a9003e2fe22d3c3a5208d126e24d821308d217c400f85ed048211e224dc0a9004e11a42f8849b1baa00c420a83611daa38ac08e8280893711a400f8c15015211a42f8801f0bda090476b821308f111a600f85f108d217b424d85a7083e2f9a2d3c6bb083e2faa234c01f004e11a40408415211e17b41fd915d09ca1f922c6d16b003e309c33b8c0c88d317b4217849b0be2007c2c6801f07f611a42f784f90a4e169c53e86910b9e2b422d3c41b18a511a62348c488b1b107c5f4449b8be210bc00f85ed0482126c09144fd8dca0cec6f1449b96e2086420f8d4888971b545e1442f803e17b488785e504850f6e20f8d78866f106c77340358732442a013c035004e36d201ac5ed00690b56247908e8587255c4ac833712b5048e1fd8948806b009c00f803519b2186c5f04035803e00d477880271bed00d60138f8b1881009e05480351b6600d463985ed006a007c5f9801f004e00d42f882410246107c697841b16e234e440a8354824736ec04183550836048a01ac2d5058600d216ac5ed08360b541618027003e17c412085a7102a0d5465e907d18c90b56161802701060d5463f42c3883617b4013801f05623e2c70342b186aa0a461fd882c804f007c0138bf3004e36dc013829118e5048e7548123221d0a460178bee824709b47ca4027803e048c14880271f1617b46244027883e186c01341418a2e35c2013c02702460a440a0844a8523048c285863e839313a41f64141a21e09b40dc866d2091048e63e8035022f00c45f74035803e2f6a013c0270152379a013d215022d007e00f8071006a050409180270c8905060138c7a824702a46f28027803e01c401a801f0282048c013801f052231cc0e482c30f82388c14bcc2522610726828878503910a465338c7322ca0b0a0e4c41b1d81050605480271b65))) (q (q (ReplayFast.packedGroup 6 0xde42d686e713b503fe4d989ab0dca266a07dc0110046272c0bd40f781f603dc6fa40fb8a3a1f0c2828e8e81ef13ec6f940bd87fe40c4258843c81631f847fb81e6811b19fc4b2406f85ce08ac1228f5d03f617aa034c7f51b2d00ae00f8fad0055009e0138dfc809f014c11b80851776013a015c01f0056154c2f8853d0b5600142e48561009e051413e802b0b96245a02dc82510420cfc421404f810a0b52015c05b00a608dc00f803d0bde17c42db8677011a138c0349203059e184c32780b1017a051c0a2818101f6073c015804f00de03f407b80ff020606947f9871914d9040e0fa8de30c82256c4b3837512b103fe2f186c9065d03ee00f805b007a17c42f7808d0cee02c405e814700a601a490184e300ea06940cc81a70c3502f605e80fb039e014c03492032412138c33b823700de03fc08b82f90716042a07fc5970a6102f602980692406482424b803d00ea40c405e80fb84fa245a05ec6b51ff60422058c01f00a601a401e85ab0ba207540e88017211e01d41b88153017a040c07f830d23de0392046c05b003e17bc2f885ab0162079c4fd808d028e051422480fb0b9a0c342938107a02a258207dc01f007a07b401281e70462014c2d585d70ca203ec08081a507921dd47f98d3b086a01da080c1f5033503ee0028053046e14f42cb87ed04dd023600f803d03da00940f382310cee16ac04685cd067a04147cc80fb0bd20f241a885eb0716041c13e892107ca249207dc0fb02020d840cf41018a4e40542d6408d803e00f40f68025092e079c2d585d72412007c118808d079a1dec1e487751a761ad413e86eb03b1023600f81170b2e1fb408382c304fa0232058c677000a016c0298237003e17bc29e85d10b9e423c0588147028a01cc247844920021942058c5ef00b619dc2e88105211e173c0028053046e007c29e810103ae10ec4fd811705460ba422485890161045e0fa8116820b014c2f1830307d904062e785d1003e016c01e800500a608dc2f7853d00ea07ac01184491886423c32a865104fa0ab40d981e30a4e071a034c03d04620c2c03a405b8bde01a42f886770b9a0cf47e7908f0b9e016c7d285ab020a0514080830d05861982082c5f100b60b9c33b80690b9a423c2f785cf003e0cf47e7911703a627ec7d280fb020a067e13e891f12561b7449741058bde17c402d8fa500d2173c33b85cd067a3f3c07d82e7211e007c88b81d30d5e184c4fd85ab061a04140cf81ad07822f1c434419f929614ac3614105820a0b0c6eb852708a9048e483896508ee257a077c7171bad01a62f885ef00b627ec7d28677003e16ac0348145024604043f680fd22be07d42e8819b0612076c07782448337378c4ad832512cd048e0348145028e17c42f7805b13f60b9c7d2822b0cee007c2c585ab0ac2048c904819b021e004c01281ed04c22b820cdc0f702ba198417b8309039e076c846802a824716ac2e881d5061a0bdc05981f51bc501a62f885ef00b627ec7d28677003e162c2db811703ea1fb4034827d0cae18d208bcde3138e03ec48f892d03aa0d1448d406993f60b9c7d2801f00d2042c3a983ff241202cc0ea81f505ee378a07dcde3138e245a034c2e7003e16ac2b0806924120434009802503da0c2408b406985ce3e942e881d5211e0bdc08182fd1bc607f447481f480b717c433b85ef003e19cc02d8c43074203ec034819f08fa0f0c174838d070e01440d98599020d03ee00f85ef00b6310c2f8867301f605140d3819902464824818810f0fda1c640fa896109b624fa091c0fb028a02142e8908f020216ac18685f1003e016c2f7867303321f940d38111030216dc24686410c86048c0cd86e70dc2268a0cdc98f133a0cec4e640fb80b6007c2f885ef0ce603ec90481e72062138c48b827d021204340d0815d0fda151c4e385da81f7016c00f85f10bde19cc0c085b70ba203ec13e8c43101a18d4156908e81f7174400f85f10bde19cc2d5830d23de1744042908f0b5617c400f856100b617bc339858b02b6041408182fd01f60c2c846801681f7007c2f885ef0ce6016c0d08c430cc9016e00f80fb00b6049e2e790f480b703ec1cd801f0be217bc33985ab024e04440a2819b1fe602143f281af0ba2016c847830d09c6040424682930ab6136c3228337042a191c3b08c3f09f630f226dcdd31c22086c27c8dfc891b134c2ef41afa412079c81882f9021d016e2f8801f0bde03ec0938145010a3fcc2d585d1211e0c34080848d0b7206bc07f91b300b629b20d7c5ef09b5049e07d801f0be217bc3398679035e19bc2d1868303ce174484782ad024e1ec40d9468389c60c1c17c83c9071a06ca337c66f0916149a33cc01f0be217bc339838b03460f24183831303ce456413185d1211e04140e986658366057426dc44b202a0a4a225cde309a602620e3c927123a246c0e384d2836709f422540fb803e17c42f784db028a02141d080fb036648240f390311112043c27187ed03ea374c1fd83eb0bca256c49f828f12a906ce00f85f10bde19cc26d80fb036605142d585d10cc9048e0888e111bfa161c09146438c86254a2efc5df1bad03ee00f85ef028a02141d085f10ce616ac0ce80f901f605748af85d103ce138c2ed86410cf219fe4ad86e312cd19e64b1893f0b0e38422edcde309a6176a26dc01f0bde136c1d08677810a) (ReplayFast.packedGroup 6 0x206460840bd93aa0b9c1878f5d0ff100b600285ef0be2013c01589d10822007c29e85ab017a00b406087bf010632447d98811105220941458d0f1b0a1f4c0a88e148183007c01589d1017a00b42f8804f0a7a16ac060818501ca2804156852d07f60f5c17b80f78c9e283a072c9d1082230441b18c91105220441458d851fca1f4c08c818c8183007c4e8802d082214f42a98a0118220d8c6488811108620a414587d3068a20840f08818817b00ac00f853d0b56167c3548553017a196c32e922d03ea2f5c2148b3a809f00ac00f85ab009e167c2f785f101ca030416b82e107910306015804f0bde039400f85f10b56167c7d280c10c260fec08383c905d2117c1f4800f003200748ac83710c9e269c4d4846b1219030602785ab0056007c2f8859f0bde03947d280c1005a14f45008fd704c63042072c01f009e030401589d10b56167c01685ef0302039417081230d463ecc07b412381ca0b64015804f0bde400400f85f105ce0b8406085ab0b3e06044e885b70246183c19883fb0211048e00f802b13a200b429e8a0101ee30443c88fc9118a207440a8829051e374a072c005003e013c060802b13a216ac2cf802d082217c42f781810a7a048c0ea822b13f60394205848114021dcc3df845f0ca201bc1fd84a722ba05fa072c9d11f4216dc0724123803e013c060802b13a216ac2cf8fa1005a17bc0c085b701ee1a8c1fd8107200204264c5899b13660dd44d841078c260b74163845f22b20fa207bc01f005614f42db8a010cce0396608883f104a20a41ba85cf1085030600f802b0b5600b4208853d0bae001440c87be805b0bac016404f803e154c015853d009e0bac17080bd94020a44608404f803e154c015853d005a013c0028a00809f0fec015882d182100b62d582ef245a44342f882888057007c29e802b04ba00b401e8053046e013c2f7923701ee041c29780bd02de030411683cf071a0e2c084871909e60502060c25d0b56079c8188fdf069e11249048489214a16f205ec01f0bde14bc01e825d246e014c11b853d017a1b2408480c10c52115c8cc40c184ba0b24352836b07221c6205ec01f0bde14bc05e8231007a097491b849700a608dc29e82f308b6030407286a50d3618a4243812281cb48243da40bd803e00f412e923700a614f422981e7059201d40728ffb08b613c405e40fb804e155207bc01f005a00f4015825d009e48dc24b85ef00a608dc29e85ab0be2041c2248147027e03dc0ba8f6505e603ec0b08fa3004a07b47ef835b0c7d05d63648167021218a422b8808821316ac34d8329091103ee01e825d246e125c02982370a7a16ac7b282f302c23e8c01280ad03da18a40d6869b035d03de16486a50ca1013e016802b0b92013c00f825d00a608dc2d5800502e9013e027801f005609742f780698a562584013c0f7004d013e00f853d005a154c01e85c9009e00ac12e85ef015216dc0cd8669020e01a41d780fb02121a7c12f8bab16c62f1428686308213014c11b85ab00a205ec679915f02c200847d140fb875e0682034c01f04ba469429e8553007a013c02982370b6e03ec03481090c4e188434f82ae8213171c2d58053046e05ec8af802103ba09741b9836b034e06747d184f3021101a612e85ef0b560c8c0bd915f0042008c0f28449214a45cc34d84890d8e0d4c462806910ad03ee00f825d234a14f42a9803d009e014c11b85ab01f6077411180050b8e067c0bd836b22e60a5447e855708b62efa07dc25d0bde16ac191817b22be008c0f284490b8e067c07d917300d212241a98862834300f4029823704ba0c8c0288074833730bc09fc231058a0ee4070831a8247116c05689ce821345cc1948cf2817b116c8b0405181be014433a8f64805b007c015825d0a7a16ac08385f1027e066c2f78147005a175c00286a50d3604240b780bc8213068422b848710d2457c1228658817b16ac00f825d0bae1a6c352800506c214f416f82c50c52445c24384f322be04242708846805b17bc09f81230a5e007c29e802b04ba066c2f8858b020e04fc05e85cd0bde16ac1fd805d07ce091401681e71112116c26f82c901ce18fc31481af86a6122205ec25d08ae21a412280bc8247007c015825d033617c416d8453078217bc0a384490245066e08385c90b16007c1fd83e7105a05ec847413f8be2041c00f802b04ba14f42d5813f0336175c00286a50d36067c0d0c5610c51067e22b848709da457c27580190391066e0cd8107027e0d8400f802b04ba162c0d083e3003e16ac0ba419b803e00ac12e813f0be2041c2d5858b033e158400f817b052a066a0d0d22d0b49067e00f85ab05be05d60ba817b890e12ea0bac81922bd04fe2f881070056007c1ff85c90bde05ec09f816f079e0e2c859416f861e114a09fc17b0b92007c01584150b16041c82183ff04ba17340ba819b216605bc1c8813f06dd05d616e82d9058a445c90085e50bc6443c26891f502e905ee01585c90b16041c82183ff0b9a0a540cd83b902f5066e846819b09da0724275419b88b60a120bdc181003e097419a85b705ea114c1628767222e07241fd89b5136626b424a899a828f1f844fd81e6805b118c1fd802c820f17bc2938106822f0c3c0374107803e00ac12e85ef020d04262d5801f04ba175c2f7915f0022008c04081ed00d20d94406410388c2)) (q (ReplayFast.packedGroup 6 0x2e6a015c02b009e17c400b801f015204243cb808d073604541068dc50de631e20a3c58103ed023608287e1011a37c208ac03d093104260548017003e125c206803d028e04540b087e1021237c20a3c0a9002e007c6f8814703e90416531855d020905d632284d3198e3be43de8ef682c316ac0f68fdd056904562d59031111206241c485ea8057172c00f804f007a005c01581150cba054e1f88314822b013c015801f002e02a42e48491185e14ac0138099016500ae08a802b0b72172440c8304805702a400f80170aa61e5c015808d027d04560548017185e04fc1f88240821325944b386d512d1040600b83f081cb3b4c65c8ed50f82398a060c79b1da502ce7808f0b19a61f04740402d887200b2027c5f1002e007c0e285ab0b6e1764027841107ea042406085d701ca178c2f389ad136602cc31981d5020102ce1fa89ad105a25fc31c80b305ce0402072c0a9002e0fd402882410fc21ec400f801707ea0392084cfad003d030600f85530a9e005c02783f50822071405485b7018220b4032865d14020c12032c1410fc2174c03240c18aa6153c29f841106c62804585870b15f1013e00b83f9009d02c677d85111e09013e058801f0b56013c0c285f1002e02a40608115071a224c30e895d04ba0a8c43c8ac902123c620a8c5ab02a20c3c18381e682a3267c03783cf08d2197c52e8b9e8283090409fc8011e01048e1c6865d0bce029c4bc830f1111030605885b701820452051c0a30bce3e7c88b8fe3111104560588017015209040284109999a3c1478687bd1ddd03de184806e8163005c1fc87e1003e16ac0278185002e17c405480f70f2e02c412e86ef0212028c47491591f3e09b417b806c82130bdc082cd4d083e375a07bc01f009e005c2f881c50b6e176407b83130ba618ac308814704ba3e9443c80070af604064d6847912e207cc2b289ae81ef007c3f080e5838a16dc032c9b312fe26d44cd86710db20192058c7e10162079c30782e70d9901b67778cc31b863e54614405b936a016c58e8ab6809f02a400b8051009e0fd42e4806d019b20b412080c58b720c12036c04f002e0fd42db806d01831e5c084818101f501b6054801700a2013c0fa405b95a62b4436a8ace80a316a4780404f8b96007c2a9866905ea174c3f0801707ea16dc02789b3133625fc07d833506d618dc0c087970f3226d2027c9b3133615dc330402b8fc2174c015836b0cc100b6066846480571f842e98a62802f17b4002802b002e0d54016801f009e1a64351802108fe014c11b84110a7a16ac31490a50966067a027c0050bde00ac00b83550106007c2f8804f1086016c3ca8829107e1b8c02881150516107c696405184ba2062027c02b003e005c016805313a201cc2f78b4723e217c41e4804e802f00140168053046e007c01e802b082214f42d5801700a21a8c35487bf0046171c2e78fd703d9014600b85f100a217bc02dc02d00a608dc00f802b0a7a16ac06083cc80a317bc00f802d007a014c11b802b002e17c420885ab00da304401080511f9601cc3d883c905d20e341c5805b08fa3fcc03a8579018a075408040c5910e22546ed8de309aa1b54421405b80a601cc1e4838d0f623f2c26384c10896433402d4051807a104412e859f02720ebc26484c700a2068c03a8997019e33ca036c0170be200b40298237003e00f401584110a7a16ac2418481140245cc2cf85d70f6201b423e84a7227e01d2036c01f005600b400b8053046e120c2409173007a1ec42f885ab0b3e01cc1e482e908be0e2c00385b90576133c03683db1e6101b60368099027e145c1388d60802f00b4062801f002e008c091803d0b8e173c0f681e90612480a062c5ef002e102c0408123003e00ac20885ab01ca03142eb80f703aa04146f1882910860d144104105803e1e5446287ed0203016c33040f7803e00ac208802d0246005c040840b01ca03140118053007a07ac03a8a5f1f521322072c5f101ca00aa062c0170246172c00f85530cce008c01680530056274406281dd01ee298c3ef8de281ef1e4408040c580e600f48224017824600b40298237003e00ac4e884110a7a16ac3df915f0906120450091730bde061415680170a5a03dc330852d08e204f42a684c50fba10fc4fc840f194614046554017803e00b401e8053046e0aec01584110b5614f43df915f0bde041450081230be227440c084110906014c11b848122e6175c15681850b6e050433081610c9e005c49d8153018e03140a88dfd02ea10b43d4871f228a321a0a8c15109ea11ba0a8c58d095605fc1d2864d031a0d0c1b38c61191e335c0a88a4e831b10b43d4871f228a11cc1a08c810cc62b1a0bfcdc71e3631d20b0c651095a129c10c847102c2365c08c8c8682c3145c1a1850119ad050624082ad0fc240043b68c4305ba117c0b08de3093637f40a0817589fe0f6a0b0c48120020b7422f8c430eda1f840b08661074a126a0b0c48120020b7422f8c430eda1f846e1849b027e050623884ab0a9a07e419c8347153504fe28085171dbd048e0168053046e007c015853d0b56030612e859f0aa60302083c861079a2d1c1e4402d80560ac4016404f86aa47c42908b47106e3e844128829108617bc27e402d800a17bc00f802b009e00b42d5810705be248c88641078b5617c41e6859f0aa6097429e80c19402) (ReplayFast.packedGroup 6 0xf42e785cd01463f142d5899b1362013c09f40a38b56079c0f48649144a008c0df844f03bd016e2db80a9002e08fc02d8006811b173c30881ff14fe2a0c2c08a8080fb0b7c177824480f718a45fb857319162b8488b823a80d33bec61a8f19199a02c4216802f1da101963f089fd1f8a18f422981e70d5e17541bf405b8b9e016a027c82d0dce1b744d58357136900d62db80a9002e08fc00385cf0152005c01a85f10b6e08fc00386a900d100d62db80a9002e08fc00385cf006a16dc0548017047e001c00f807b009e14ac2e68490809f00d403285b70152005c11f800700a2013c2db80a9002e08fc0038fc5020501ee2db80a9002e08fc003805100ca3f14293807a806b17c40548017006a01a6028866102fe0e944ad403580d216dc0548017047e001c03e83651be2149c2db80a9002e08fc00380651f8a040c01a81b080fb149c00b801f015216dc11f800700ca17c403e803d003207b40df80230b6e02a400b823f000e1a6c35285cd0be201947e2808c81332b3c0c78ab4811b16dc0548017047e16ac51283010c5210cc21b896e80fb3f141fa82e7221626c44cd89b50dba04fa03dc3f514fa2a0c3738a6e80cb007c00b85b7015208fc00385cf0032045402dc3f512b9013e885839900570e5c83b40198b6e02a400b823f0b8e001e2f781010152005c00f85ab00f601942f8804f0056016c2eb825d079a4144003813f02a6005c00f807b009e016c01e9225003200748ac837100f901ee00f80650be2013c02d802b00f6013482885a5044a0b7c1e7407b80ca172c40c80ae80cb013c02d802b003e17242f8806500db01348288225079a05bc1e74065802e0fc400f80170056016c027803d0b9217442f887b1015210542088065079a02cc0b787eb079e3ff41c3838b02c20d6c37587530d0101962e4804f003e005c015805b007a174424b87b101521fac118813f048219743648f6523b9013e02d802b002e007c05485ab0f620fe404683610be2013c0c285d704ba3e941e6806d23fe20b403283570281013e046802b00f6013a046c01f002e0fe402d87b1005602a420a84110b9202342f885d1013202cc0518240813317c40b2812302a102362e4801707f2016c3d8801f038a02a42db85d9136226b40a0862f0bce178c4b88147135d01ee0418355002e007c054853f013101964d989ab13621b8409f400790f2174c37783130c22001c59a404f802e0fd4027405b8bde00ac00f85ab011a02fc0c28065010601348288355044a14bc03d89fb00b60d842eb837f06c60ccc12e81d509ce050c2f0857080b7007c046807b044608c4015806501060d54828852f009a08942d580bf030a005c054904300b6179c134407b805601940418355011a414400f85ab017e061400b80a900f60d8c273805b8a5e0fc405980cd00b501ee015806501060d5404690510a5e0134112801f017e00f400b80a90ba2410c1f880cd092e079c03d80c1061609a2032c10100c902b60568628818b333476c8e7b1e0a02c40c340bf802e0fc40158017003e02a405f85c90b96169432d865d10d62ea205fc01f002e02a42e485cb027e02bc05f831703ba23143bc8104817f172400f808d007a02bc00c8078815f007c2a9854f0056005c05485ab06021134243810902f502b6118822319e62dcc5968f6508b202b4067408d802e0fe4015808d01060d5400f8017015216ac05f81850be202bc059899b01ca0ea492f8e74815f02a400b801f0056023404183550b5602fc0c280c501ee09742e8836106fe17c417380af01fd03de01581650be20b9c2d592092466051407b83090bce25e20a2c01f222e401a062c02b011a02fc06285d106c2007c12e837f066216ac0c2808306aa005c05480ff828a375413e8a1d14660cec510406d84da322c0368a5d199a117471c40c5803e005c05481e711121f847cf80c19916179c52e886b1e3102fe00f802b011a020c1aa8017015214fc2e480998b4a2be45c9804b175200cc2888750811b005c1fc8065802e00ac05485ab133626cc416895d0ba204fc18080ff0db213644da404f803e005c01581c5015216dc2a785530b9201940f1882d060900ae2f7801f1f5a00ac00f80c5011a070c027804d04ba17c400b80a900a23e7c49885e701320b345e880730cb60f240fa4099809a02844988083007a0b7417880bf01920734717408d803e031412e85f10152005c015805101820f34208804f011a066c04c83f10f6226cc37089b0833706ac1f887b100fa054e3bd8240813302643f08313131a0a4a060c5f1018a02a400f801704ba030404683a507e2266a066c7e107e227ec6218918818b00ac2088017003e02a42d585d70a7e153c2a980c506c628044cc8b0a818b00ac20880a9002e04fc0a985ab0bae18ec00b83f10199026641b80c50131054e2d580a9002e00ac208801f0bae04fc2a9854f185e07d432e8a010fbe0c12084ca6b083e2e4a015c01f1f5a013c2f8801f00560974084819d079a02a400b802b00a2007c0278109033a009c295804d1f3e054c0cd419d8ba212420cdc5e70b19054e00f803d002e196c0a94109803e00ac12e85f1002e02a40288175011a05fc1d2818d0d22268c4e683cd03520424496418d8a2a3bda0bfd24d1da5042628a80ee811b14546eb402b803e013c01e8017015200ac0a98b930836)))) (q (q (ReplayFast.packedGroup 6 0x14033800101ee1f940038411025607bc292869d07da03b471a4067806a019c034806d006e359c045827117a501a669a842b1d79019e01b83e1000e1f9c0338ebb20260292033cba31e6605047cb4035824a00d2032c8ed190900d601a805d144e019403380070549019e20c8c5f195e25046674065806a01745138126806b049402e806500d2019c8f8803480cf01ac033805c80d7017405f806500d2106400385f300d62ffc78e4069825201a400391f10f2501a65d1809080cb02fc02e806500d20414033c0670c0901a601b808b0e4a240420c80070be6185c03488c91bbd01a64648d5900d23c72032c0bf1bae040402d8129045e03142fc806f00c9040600385f3020200dc0458725120240643e39245028309c46b2412798c2109466340bf80ba289c23380bf024b41440008109800e1e4a05fc0bf0832183205fc125000e02fa082c5f90832107c07fcbff1ab9033e20f8d87083a3602033c03701161c847d3831d00cd03168a287251202033c0628d65119234d2062c57f0189033e8a287211f4e060c094854b01233bf42128d6480ef107c1a6406b883e033a02ec06b00ba02f4000406b80ba02f403b8091007601ac07f8d03020a01dc02e80ff1a1208a4221850b19fa1a4c355876e820b03fc0828d7b0d7634f2082cd8719f103fe20f805c8123017404880bd800e486a048c077012208a4033409180ba106492e8dec80f3106405e407780f2414402e8001000e3d0403c8001000e414402e80770a6901e603c8c7d00f2340c048807901fd0246048805d083201e43f380bc8123017403c8091020703fc20e8d6e81ff10ac701409180f2001c70090551bfd01e603b862d00b901de3c2805d824e0174828800116aa1054833811101fd017602e800702110176093805d0076041c035c05307de092c2ca83ea80bb049c0958603028237cc2248b650452375c082814300d601743498df880d7375c49e810280bb001402e906707fe014c11b803b0102362c0ab807700f201ac1da815b03621bec4df407990d2168456c4077a0ce0ffc0ab803b00ea088c67983b522fd01760298237007601741f4807700f202447b241438222040a048c03b0102419c04883ff03ae1b142d0414187a22d94224814102861aec799414393ca26ea0a0cd351b761ab475d413f800e08bc1388d66825718240038606824f31ec5b289f8817f45143908fa7017e060a092c129024a359c6a882a71ac504960928275024d04a675684251a6902fe4f280bf1d7501a613883a500d1049e0928f8b1d7904962128efa8247150c3a84117883216ca062c42b018904568ea914282131c4468041079bca109468041039bf237dc3498102820b0fc44d341038886150c15f41019e0210946b440ff9be637d427b8aa31b6903ee20c8dee81ef01341f7922d0ec9039620f8a22819f10646c38d32819b08d439440c59bee1f9c6fd40c1944e31ea05fcf8b1e6502f620f8d52817702ec3f240b39462260a058c0db201500b6012802c815f0fbc25140ad80760fbc3bb40a99f024064054827113ae1fc2054c5bb04e2495c81440a38752023613982e520d501f60988411012d018e296806280f7001c6e8406fa20e3e4c3e3406da20e1c947c0919c80d31cec8a240118d220042032cf3d085635a202dceff084a359a028c42f1f42021418040078bda001a027c1290ac500b6009802c80330b8c00c403588321452011c3730691007e00285c2802b00f400a401985da20c200bc64b170d001e2f78006802304942504007803e3eb42db80a9002e08fc003804f0d5200d400f805106aa004401180190be2041a028c5b70152005c11f8007009e1a6401a889300a20fc400b85b7015208fc00385cf0b6e02a400b823f000e04ac2d5888b15062a1c1bd86db14f9013e01a85b70152005c11f8007003e013c2f880650b8e01b400f85b70152005c11f8007009e020c03285c7006a17c409585ab07ea01a42e785cd00b60d8c1bf807d04560b9c05e808d090e01ea032c01f0b6e02a400b823f000e00d402785f10106171c03285cd00b61244187829c80cb005c2db80a9047e001c02785c7003e00d42f880830b5617341b185b9022e016e2e781e706ba0e82027c0350b6e02a400b823f000e007c02d85f1009e00f42e380650446173c051835d02c2197403782a88147173c2f4877b0ace3f3c0b0406f807a1a9434d835d075e082405640658b8e00f42e785cd0145013e05480170be2016c2db823f000e00d4095801f0b560fd44d8882d0b8e26b40278949061e3e9411582e700de1a9434d8f5d0b9a0c445fb81e280b716dc0548017047e001c01a85f100ca08342e7805b1be219840ba896102fe3fcc0c685a7122e0494663405b8b6e02a400b823f000e007c01a85f100b600f400c85cf06ba07b41f88b9701f606ac80a89aa80cb006400f80a9002e16dc11f8007024e00d202dc12b0b6e08fc1fa89b10b8e26b40278479061e08ac1738f5d135e1604034404f8b0e182c77d4035803e3eb401a85b70152005c11f8007009e0d541f885cf1115013e01a80190b6e02a400b823f000e007c2f8805b007a013c0419051009a01940598225018a02bc86d8cf31726012c58587c116dd02be2e785cd0742079c818836106ca06243408a02809f005c1f885b70152005c11f8007003e006401a85f100b6) (q (ReplayFast.packedGroup 6 0x2941608009190a0a0c1cf85f5050e09a43f984cd0136146406d83fb22ba137c27489f114b62a54569831901d207cc04c8246801b029420c804f008a00346f64045814a013c0228c83083a011c03082830fe605240b6809280c33b3c7788f52808f17d4709400d8832026c01982c1001232bc5848b0700190116002804f014a0164916809b0582002403082830bea08943f982430a6e0f440a4857504d20bd401983dd0f4e1c6c3d187430a32036c8f683fb00d206540238045152e2c44587837680c300cc58a8cb7162600360dc8f8300ca3dec3d2879d01a60364030820f1f020032052c04f0052001405280a9016502d602c8283073e17d411287f304d2090c0b68bd5058a0edc7e685330d4e183c2be40b39b520b0463840a988fe0594290923323fe401c86d8cb504fe003c00e80410cf60bcc1df910501a20c2c3939146814b013c20c80a921e645ac0528dec815336a492f82c1014a325c2fa8243063e3292052c2c1018a45ac8b6404f809e107c079406b81ee3422027c41f009e001c0db404f883e00a403580a504aa094402780a9083a02ca054cd291a3a072c68d40a5805201ac20f841d009e104c04080e319ee036c20c80b3007e46447dc8cff19ea33f405280a88167036c6848cf916362c5c032404f8826417c09b84c31efa403c21f804f0d16458c3d289011f02107c2dd84ef1a32156469e408d882604dc80784c30a4211fc040904106fa030405a406b8c5a2ca400380f480cb152c7c1923d228e1e943fd81f3008a3e04046404b86422aaa014c0cf083200a490d800723123c1c60187f7029210648c4800721e605b492f90d71c7500a620c8029019e00140359189009603ec03284b500d217d40bb4065a31217d4059838304a2100403240fb8096462420c814e80971fdc8c4841921e605cc02584b500d217d46f540b38b6e0e12025c99300aa0074007828323121fdc02580b31efa094433d85f703ca055415540b38bea02ca064c0590fca0b34065866b019101ae01480cf00661da4035841d01f60416887826d247a36fa080c5071c5103fe1fd8449159503de67c81cb19f903ce20d8d04819f1edc4e2406b9efa044414040698066048a033cd3303963532014d21b000e00a41608b29050601a403380cf000e01ac20d8e98819f486c0038029165201a40338283019e001490d802900d2001c59480670bea0a0c1608033245a1fcc121814902da15d422282112172420438e8f630f8214fc6c284a501e62f5429d40cfa4be01ae090806a80d30b040038b29083246247834029a43601a40679189083200a2067c4190506001c87980f7019e333c65387f3029205b42d740cf81ee17d4879841901fe497c0678ccc81ff17d414187f30486020c003841707f6457427285dd22bd03de87980070066339465085f519c6150c3a8851d0bee339a034c0f72436001c034841f18d101a62858443083e3fc4034849c81ef107c63140f5883a03c620f8d0a81cb0b0406240cf9f1a40247dd40c58832107466840c18826020419385b1026e130c290900f01720df422b821e817f038c48740bb822204ec1458196816f100c5fc40b39d5e440478240a98642278a052c2ad2152457a035c519005e01ac4f9409384ae036c28c8b5a812304e41dd85211ebd023610b821c80ef057433e406f83de0fb2036c369061606d2028c32d0d0a0142035c7210e46400c3a180db0d7e127c0c840678fee0564879918900d617dc20c802f08363c4c0338e3680d710648799189000e300a033c11b00cd01a6346861880cf144434684a080cb460c141910c80bb37843ff910e809b01341e380b300e9016e862809280170194003805d20a2002c3bf805a80cb0db402ec05b001611b202dc00b1b8d00d67c08f6301e9002e02e8a27001600d48288001000e019201ac05d006a002c513862c806b0174060800b8016000401a80bb20a20422005c03500b6002c0348067015e1cf2033c00b00b601740958603183a106c072400b80b6106402e80690016019c3f385f301fd019e08a812a801701a4003805b083200dc04587251202002c3f385f31ab235349228d5c8017016c01b805d000e022c3928f8100d204ac03386cf0836002c6ef8d75049a362c1908d1880d3107c02d4067806e022c38e841b1ec61b3c6ef8d751b16327468c8149023203c202dcd0100ce00d402e805b015e014c002812b0c061a74208813f00d2375c12e81f1046e0bea034c60302561a74208852523c200dc21580b71c89016e033842b00b5019e00381070fce019c6b290551ac5019e02e8007020e1f9c09581151bae37e48a280a90e4900d601a805d00d2019c513806900d60a9400387e700da107c62c406d883e319c4418c6880d732c4630894119b6001c2158cdc80d3014c00290510002443c07b87e5000e1044865812b03de149434e83ed08be03b421884c080cf019c034806d00d601bc2fc806900ce441c3928f81233a01dc5ff8d8280ef107c033406f80d601a40338037006a017451382670c0a022c39289011f0201bc067841f07a634fc69885bb011a0cec889406f8a4a0fbc09c9143077a1a843af9181086229a41b985910ad2193c47e870680d701a4033806b00db107420f8d3e80d700dc04587211f4e1c947c0919d1f36107c6be406980ce00d43f3800700ed019e01a805300ba) (ReplayFast.packedGroup 6 0x1c006804f030201ac0388cc1015a080404c8eda80d7107420f8017000e0034635912d1a95013e20e841f002e001c006807900e644b46354039802e001c20e804f001a107c6be807100163a8428c80391e3633c201cc41d009e005c003800d083e35f420c8f17082a2d548338dbb022201ec01c82811e89013e030841d009e0034038916500d501fe28c8f0880d700340058017000e45144fc871f083610fc3d48e9b085a142c8318e9513123a92027c41d002e001c0068061009e01fc035404f8d760034038804e80ff2d54642407b801a01c40058083002e001c01d91790402032203cc00d00e2002c00b800700f232a2030c41d00c2005a03cc20122f20ff2039c017000e00340058e6a80d7005c0038dbe80d310640348016809f01ec00b4047802e001c20d8c1d1d3500f601d917a802f005c006836d08e9005e01e9165002d00f600b803d001a0db420f925f20aa45146938725015e24044648d1a807b00340b1800a802f005c20d800d06da107c682401584a2005200bc03d008e0004006804f002e01cc01d80790ebe114403f80cd01a2144c0358fba80ff361c3294079883e15aa039c03d008e000400680c30fce0a9200bc03d002e011c000800d00f21f9c081404f807a011c000800d0016497c3f3841f083a34aa023c03d0002005c02780730002011c20f8d0680e7005c01e8001009e436420f8d6c809f01cc006800b009e0bfa039c00d00160aca023c513008d00f600b803d012e003403f8073014a003405784b5089217fc297925080e701fc039800d1efa044403880a90a2602d405c83d5083e341c67a80eb23421e3c16840b9801a01c420f8cfc816b144c00680710d26107c6838543075902a60068071079502961c182511efa08b401d808122f6151400a80a51abe01d40d39042814b08b42cd8888812f003401e803b012e0d6400b80a524be01fc60387471f06107c3d18f87001a01c426580a907aa33f2054c00d00760d6403884191a250296006803d0076025c1ac828d030245ec0548e6d0e8e0292054c00d007a00ec8bd809706b2005c20c8eeb03963aba052c00d00be107c2044097802e01fc1e889e50892110c4dd407f801a01c44e2407587fe2284002807501be069c0d281990556134427680c7022501de0e58db680e700341c182511efa08b401d800522f600541f88053046e357c45081a7034a0664054817105560e5c268406b8f561cac221847a807b005c01e800d00e21d6422489a707de045a01ec00d00e2005c3ac8c810a860f647d387ab085a107c8164017802e00f40358001001a107c67b856b0fce4364683406b801a01cc01d841304f20e0c20f800d00e201aa01ec03d083a00040784067882612da01ec00d007a019c01d827880e70034038862c807b003423f803d00ce020401d917908260d641c1830107a242a420e810113ca26441908db111063bd2033c00d00be107420f8584807b00f46cd80c4807b00340388419083e019a00bc00d00161484002809700a608dc00b8b47007a01dc1dd903b0272037c0708f650362089c124857510d2082c22b84e9038202e42f5403d80a6001401e822d00e60e740b84077802e003404b87e70016148451383d10bee14dc1358a890a2e321a00bc00d0016025c0298237000a1484513801707de08e45a691810ade01fc1d88167036241ec09c83971731005e006800b012e014c11b80050a42029411687cf00e6357c03b83bb0272135c12781b10c020e548a18017092d01de0068521144e414463b80b502ba0b4c03b40b59902321462a8c6f1f120c8413b9252815306f48dd88cd0ce902960068a271902220c0068a2718e5025e20c8096813310847744097801a289c63c4093840e0c02006c41f0019013e28580478a7210b2006c0bd001a011c14684dc808f003420c8bf9083a00340238c0523122f92020c131090a0adc867400d883e003414680bd000203cc05e800d051a000404c8093012e0e0402783fb0256147c4d585191a4e2e8410d8faf00822fc2027c097083a02f4006828d000202640498d0b1b0e038c052841319ee146406d9085121e33e43d7851f009e1892052c0a50a323c6c62a40a598ae2ffc2f98d2c8133003405e828d000203cc04b80930132148423f8413026e130c263843f0d1615b48b14099801a02f41468001012602647d58d06813302f4006828d0002315420e800d017a0a340008d0b0be62ffc6864097817a003414680010f6e340a049c0bd001a0a342034069800e37ba030c00701e1013e68f80ba806b44841908725006a1c72023cbf5001b02f4006800108d900a61f6859307d10036014804f001a011c030838080cb104c2428131219e160c26340618052013c0068add22a2003c3c54047a256104c041918900b2443c3f2893113be09ec030825920be025c0238179019630248ae858f0bf6081c2578300808f443c1fb85fb008d01868c48413070610740828e12808f081c121400d817a0032022c42318f10036027800d008a38f4022804708360b040198e7719d1011e2fa80e4808b01148c48e09084e384a022c2c100b223b44c98cea801b10640068ded08320b0463c400d801a02940278029000a0114032841d22d2011c1fd818116c2038c916825700c2278409e824f016901960228c8280c30a5c72b4045809e00140068221245a))) (q (q (ReplayFast.packedGroup 6 0x1841b68af10246026401d80710016026c86780a5006e032c39a80d8814b01c4100409b800602660308029800e0db2001c003005102160308071001600da034c41320cd0186001806880bb03dc025c0b9000e42ba004c009019d00fe0018007005100f608f8fe6805b08cc8fe402980d20036023803d010a00a40388449001a0fcc4d3402980e200a40c080e302821124006803f0bfe0182014c03700b2012c03890070892003407b80290132013a014c0710fca099407b815f000a0eac02c9007022204dc04d82550bfe149c014802d08be187c02e409981ae048c04d81350bfe40542938a34809701c4224800d00960fcc12c8a78809700342248071009606040a080e300c217e401f404b8096378401b404b806e430c007893100e21dac0918fa10bf6032c1fd804a811f045c004811a810b00f4042808f002e01c4027807101320504090850f00b243f439187432396064204cc085006d023e0468099011e0116022811a813301c405b408f805e43f439090f901710236101811480b7016c067408b81fe0362042c07522d601fe3ea8077884602e203ac0d9084e1f5202dc423017500f601e8046807f051429789f4807b00f4000805b006e00fc03a8af1002d01d600684490a1e038c0a089f5088e01861fd89ee80b742fc01b403f800200e401f8123006e143c1d18061002e1054580803b00b6419c02685290892003455c4061806e048c02791930e7e3fc2029c141006d00f6023803d000101260418204807b00f4024876b002d0126005804f005e475c045403d800200f47d68017008e00fe06a8122807b1f5401e8073008e00fc005804f0246005c1328137009203143b880c280930c8439b87a71fe100fe03980470016013c887826d1d063e443ae403d8246002c039803d007e03d405480af042646743898048807f023c3928f81233a00e201ec087024600f407a80ef204900f602c808f0e4a2bfc7c0919d1d06030c13687c480071f8c003800301ed005685482ad0601000e01e801501d60184001805301ba048c03b8693007e032c002808d1b1601d42fa803880ef0014046804680a700f400a80eb00c2000c06e805300ee3fc43d28901119201ca03bc13501ea01e412a82bc80a704d4209912b201e01fc3458782807f04741a5403d802a00fc001806101d6001401e804700ee048c7f887a51f02000c0298d8b0fe20c84065407780c2005401f80b12322011c2f980539fe202643d2403f802a03ac0308003000a00f402f803f0246011c3498039007a17d422483fb0bee1ac40068acc807f00fc0294015800600541468142807b46440464015800601840758015010a00f4002808d0246029403b40758892003403a40a582461a4c039800d014900f601e804e802b000c00a804e81ff108405c40eb8852036206fc68f0d2603aa06ec55100e5035e349834a813708a404d40b18d5a041a04dc3d1001a279407f40999202391c069408580160262036c00b01c10186042801700da03dc02f802f000600e406f808b133209c480589f90e4a15242a0866d0852037406b800d08823e040dd80d90fe201843be80ca810b01b40a1800280db2d6400b4043810a12141804003806e1f8c003806d0faa02c404d8003009e03dc3a68551008e01cc01f9191219e010a058c00301ee1ab409d81068137026c02780b1002d026e001809b02771f9c21280b88137026c64086ad1905026e07b9055020d000e01c8003028e026a021c1230276032c027814b0085051e6cd912b024603dc0e580728087010c8f690350e2904f6347814c800700e4023814701361f8c07b850f0886000c2fa810705a21e8c7c388910279026e04d8016828f011c3a6804e8137026c5948038828b146c28780ea827b048c1ea80ca80eb0f442498074814b152c2df83de80eb1ac409e4053a2f600e200ac2290076020400583830a8a005405282511efa08b41f88053046e01d209ec9e50e9101b604d813c809b0d7c026402d877201b200cc2db00310086010802c803f173400f41438016013a0a0c0db009d04fe1c98b04827b10ac034400d801a2d92077c00d01dd04ee006906e826f003449e412b801a3cd2094c00d16cd049e0068bbc824b00345d64123801a375a08dc00d19b9045e0068cda822b00347454113801a327a084c00d19bd041e0068df6820b00345e04103801a3cb2080c00d1e7503ee0068e8881ef00346fc40f5801a3b72079c00d1e4903c60068f2281d7003479440e9801a335a072c00d1d0903860068c3e81bf00345a840d9801a37d2069c00d1bf9033e0068f2e819b003479340cb801a3632064c00d1c89031e0068e3e818b003471940c3801a38b2060c00d1e5502f60068e868177003477c40b9801a379205ac00d198d02be0068ef6815b00345c940a9801a30f204cc00d1841025e0068eb680ff0034753407b801a396203cc00d1d6901ce0068db480d7003475e4069801a3402030c52108fe04b40ab815d15c9013e0068bfa808f00346f94039801a371a01bc00d1b41005e63d800d807200dc03f800d00c201c40058039008e107400b8007242a3a52023c04722ca00e2023c04f00720034146800b083a005c003804717fe3a9201cc41d00c2005c003800d007201a40568c8480d31074034404f802e1074003804f1ba200e42bf89770019013e20e8039002e) (ReplayFast.packedGroup 6 0x32005c00b0302026473f4025929a004a011c00f0075008602f8052803310447da845f226a10dc00c400380060134030401f8146018200ec99f00c1000603080030001006e9088060803301241804013800600e2008c0030799003600183ce8013057c0304005823200d2001c0050bf60184002800700060034208807107f60022006c04b00090026030804922ba1bb488787e501da024a002c0f70582004400280f700e601842a58071009e00c456240058022005c004838308020034009800501150036030865f0cba015414185ea800b018401e90db00320944002867b05e60b14396899300fd002603080091efa0444038804f0036003487180fa801b01846cd80710019006e0308d9b00e203cc006c0850019002603080191efa04441288d9b000a002400782290246006c87880f7008e00a406384270191006e09481250052049a009c0612312366c0064011802a005a004c061004600240108007008a1f940308009004a008c0108007008a046c00e81230036042408983a702da03a4284914f00b61ae42968ac280130184011801d0246006c038804f005e002400380110166047c04487230e86004c0a4816d058204040c981028027018400e81230012001c00880230166047c038804f005e022439090030506474c053401184b60182004c0610012378400787928013015c011805d0036034c00980090022004e03087e500c20124013848508220c040098055003a048c00d816d02d6453c028805b003e171453187e110d5009e00d80d28013018400e812302da01c40278033084e01840ac816d0036009c2958023003a048c00980e500120e9c035805b04a629c2008c0610fca018400d801d004600ac038804f005e048c0088076804b00940304033819a033c3488bcc8057018427a8027136e05b409f40238086008607b806100e2013c019801d0036048c0118543027a034a00ec061003a00844c9812f04aa4612010c021002d0076030801d22560032012c26502b2378405a87f70b39008601580208047004c0834021810e007602e806100420564001801d0036018a010c061000604cc90740138bea000c03080410fa20a6c3998159025a0a840d680ab036201c407383191bc2003c010801309660fcc53d401380c21f4414d829f0e6600940098159025a0a840d680ab00e2039c18581e50632034400d800f17621e5c011405b80c20a8488740418082006c00e852d00ca17d42fd805c80ab01a403040418bea000a00dc01b0bee000a00dc061090a006c02a85fd00b601742098131219e0104009816b021a12a42af405b8bfa0154895805c80b31f94030405580c2101400b802b800e0162004c0610012040a00dc06100ca01e400e8071003604cc07181230bee00ac3f280f900aa018403880e3006e0184002802b003248b41d9806100e2013c06d890f12162424281833b0012244c34e810280570184038804f011a016c06d8503121d006e2fb8061090a478c00d816900ca01e40028071009e00ac9168019076601b405980db120a243c0c5890a80db018403c806c8057018403c801d00e2013c046805b01b6140c05f401b80c2121400e87e51912042c00d8021132600ac02d407980c205641e287f7001a04b429281b080cb44ac032406b80c201c4027800700f201ec87e87211f4e01ac8df80c1084e04aa035c097084e01aa03dc06100e2013c05e8ef100f501e60308071009e03c4778807880ef033421180ae80d301a4211810480db01c4071405580c201540b480a080cf002c01b401d80c20074006816d0fed00760308b890f1a03f400e405d80c2023c02cc2c101ed015e160805c803b0184504813302da122c087801d0fda12e4268404981060182015c6d1099d0076028816b071e41da007c06122d6019c001801d174e003c03390db1c3600aa00ec067047a000a007c005001e019c001847f0d8a019c0b2875b0139003e291816500ce000c83d86c1209611fc036800f1392020c8b583c50122027c7af90db1f3a41e44ee81230f220b2c31189890b6a09ac18084bf14c5003e00e800f1f6e01b200ec00f00da45ac4ee81650a46272430a8f9c801f01b40b285231392019c803801b001e007402c805700aa000c83c847f1312189c36283b5009200048ff867b220a0c2c14d81e480db148c0b291030006019e8798007000100f60b9923080571b2c0b9802a807701b401e80e080530c8401440159f5a005400380370faa01dc00387d500c245ac05440158086019c19a84150102025403e803904b2005403381810076026602f80e2802b032c190801513c5025606d803a80fb019c01d828d000e0252021c03f00fa10542e28042812b00e4037c07302fa1f52033c03f0572048a026c05900dd00f603880608017013c01e91d5001500f6027803b024600f40018067002d00f604c804e8077013c01d8073009a00f2034d22d015901365aa8060807700ec04d804e807706040278061001601c401e917900d200ec20984bd012a013419a81c500160a6403082f7065646c44c040a381060c9a01ec00b087e00f400b40858246001c1288383231217d420985f707ea037c3588a8480532dec3b7400b80c200a4030807100721f5405280d30016028c04240a5800602944c480748153109c06c40a586da0182005c01700c201c401c80990faa)) (q (ReplayFast.packedGroup 2 0x2001c001002a005c0018007000a1f540128106800b17e40018013000a02640038021082200dc06983a90a36002c48780110a5a007c00685c10b8a00b40374005800e003c03a400380ce007400d8015002e000c09180050195000e03380590012003c00381390032000a00ec0b900ce1084011400d803a) (ReplayFast.packedGroup 0 0x3007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26448 : (runProg 6 (evenMask 217) (s26448,get4 s26448 0) p26448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h39 h44 h72 h74 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),(R Z5058 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),(R (R Z6760 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7280 u10 10) u74 74),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4308,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,(R (R Z5468 u22 22) u36 36),Z1183,Z1183⟩,⟨(R u101 Z2307 101),(R (R Z6913 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7460,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z654,Z4730,Z654,Z654⟩,⟨(R u27 Z1401 27),Z6018,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u120 Z3307 120),(R Z7775 u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z777,(R (R Z4831 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1570 27),Z6398,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2649,Z7170,Z2649,Z2649⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3998 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R Z5138 u36 36),Z1016,Z1016⟩,⟨(R u39 (R u37 Z1969 37) 39),(R Z6821 u104 104),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u121 Z2941 121),(R Z7312 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4416,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 Z1236 120),Z5601,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2353 u38 38) u45 45),Z6940,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨Z3200,Z7484,Z3200,Z3200⟩⟩,⟨⟨Z686,(R (R (R Z4758 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨(R u21 Z1455 21),Z6114,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2465,(R Z7074 u104 104),Z2465,Z2465⟩,⟨Z3375,(R Z7803 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z810,(R (R Z4856 u8 8) u72 72),Z810,Z810⟩,⟨Z1617,Z6590,Z1617,Z1617⟩,⟨Z2688,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2688,Z2688⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u8 8) u72 72),Z88,Z88⟩,⟨Z1038,Z5191,Z1038,Z1038⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6859 u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2975 121),(R Z7373 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4532,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1330 u10 10),Z5736,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2376,Z6980,Z2376,Z2376⟩,⟨Z3240,Z7552,Z3240,Z3240⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4785 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1510,(R (R Z6178 u10 10) u74 74),Z1510,Z1510⟩,⟨(R u34 Z2547 34),Z7094,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4876 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,(R Z6624 u104 104),Z1650,Z1650⟩,⟨(R u120 Z2780 120),(R (R Z7214 u10 10) u74 74),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3763⟩⟩,⟨⟨⟨Z149,(R Z4152 u36 36),Z149,Z149⟩,⟨Z1141,(R Z5379 u36 36),Z1141,Z1141⟩,⟨(R Z2220 u108 108),(R Z6893 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7408,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z608,Z4616,Z608,Z608⟩,⟨(R u91 Z1383 91),Z5799,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,Z7022,Z2418,Z2418⟩,⟨Z3276,(R Z7663 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z757,(R (R (R Z4806 u8 8) u22 22) u72 72),Z757,Z757⟩,⟨Z1541,(R (R Z6232 u10 10) u74 74),Z1541,Z1541⟩,⟨Z2594,(R Z7147 u104 104),Z2594,Z2594⟩,Z3524⟩,⟨⟨Z927,(R Z4911 u36 36),Z927,Z927⟩,⟨Z1765,(R Z6723 u104 104),Z1765,Z1765⟩,⟨(R u120 Z2836 120),(R (R Z7246 u10 10) u74 74),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3888,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R Z5089 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),(R Z6771 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7284 u10 10) u74 74),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4328 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5488 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2316 101),Z6917,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,(R Z7465 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z666,(R (R Z4739 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1422 91),Z6067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2445,(R (R Z7050 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3317,Z7785,Z3317,Z3317⟩⟩,⟨⟨Z787,(R (R Z4838 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1584 91),Z6476,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7177 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨(R u39 (R u37 Z1973 37) 39),Z6830,(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2945 121),Z7318,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4444,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u120 Z1245 120),Z5656,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2358,Z6944,Z2358,Z2358⟩,⟨Z3204,Z7507,Z3204,Z3204⟩⟩,⟨⟨Z699,(R (R Z4762 u8 8) u72 72),Z699,Z699⟩,⟨Z1477,Z6136,Z1477,Z1477⟩,⟨(R (R Z2483 u104 104) u108 108),Z7079,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3382,(R Z7807 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z819,(R (R (R Z4860 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1626,Z6600,Z1626,Z1626⟩,⟨Z2693,(R (R Z7199 u10 10) u74 74),Z2693,Z2693⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4048 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z5210 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6870,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7383,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4546,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,(R Z5754 u36 36),Z1351,Z1351⟩,⟨Z2380,Z7003,Z2380,Z2380⟩,⟨Z3257,Z7560,Z3257,Z3257⟩⟩,⟨⟨Z724,(R (R (R Z4789 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨Z1519,(R (R Z6190 u10 10) u74 74),Z1519,Z1519⟩,⟨(R u34 Z2558 34),Z7114,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3489,Z7843,Z3489,Z3489⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4884 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1654,(R Z6628 u104 104),Z1654,Z1654⟩,⟨(R u120 Z2791 120),(R (R Z7232 u10 10) u74 74),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4162,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),(R Z5443 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2226 44),Z6898,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3100,Z7430,Z3100,Z3100⟩⟩,⟨⟨(R Z616 u108 108),Z4662,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1388 91),Z5851,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,Z7027,Z2427,Z2427⟩,⟨(R Z3288 u56 56),Z7680,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z761,(R (R (R Z4812 u8 8) u22 22) u72 72),Z761,Z761⟩,⟨Z1547,Z6276,Z1547,Z1547⟩,⟨Z2623,(R Z7151 u104 104),Z2623,Z2623⟩,Z3545⟩,⟨⟨Z932,Z4991,Z932,Z932⟩,⟨(R Z1813 u103 103),Z6737,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2845,(R (R Z7260 u10 10) u74 74),Z2845,Z2845⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R Z5100 u22 22),Z995,Z995⟩,⟨(R u101 Z1939 101),Z6784,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2932 121),(R (R Z7289 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4348 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5507 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2325,Z6926,Z2325,Z2325⟩,⟨Z3174,Z7475,Z3174,Z3174⟩⟩,⟨⟨Z671,(R (R Z4745 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1426 91),Z6087,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z7054,Z2449,Z2449⟩,⟨Z3341,Z7789,Z3341,Z3341⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4843 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R Z6570 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2678 120),(R (R Z7183 u10 10) u74 74),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4014 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z5150 u36 36),Z1029,Z1029⟩,⟨(R u121 Z2093 121),Z6850,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7351,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4476 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5691,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2366,(R Z6951 u104 104),Z2366,Z2366⟩,⟨Z3208,Z7535,Z3208,Z3208⟩⟩,⟨⟨Z706,(R (R Z4770 u8 8) u72 72),Z706,Z706⟩,⟨(R Z1498 u85 85),Z6150,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z7084,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3445,(R Z7811 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,(R Z6612 u104 104),Z1640,Z1640⟩,⟨(R u101 Z2738 101),(R (R Z7204 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,Z5282,Z1133,Z1133⟩,⟨Z2170,Z6876,Z2170,Z2170⟩,⟨Z2998,Z7388,Z2998,Z2998⟩⟩,⟨⟨Z565,(R Z4556 u36 36),Z565,Z565⟩,⟨(R Z1357 u74 74),(R Z5772 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2389,Z7007,Z2389,Z2389⟩,⟨Z3263,Z7634,Z3263,Z3263⟩⟩,⟨⟨Z739,(R (R Z4796 u8 8) u72 72),Z739,Z739⟩,⟨Z1530,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1530,Z1530⟩,⟨Z2582,(R Z7137 u104 104),Z2582,Z2582⟩,⟨Z3508,Z7848,Z3508,Z3508⟩⟩,⟨⟨Z914,(R (R Z4889 u8 8) u72 72),Z914,Z914⟩,⟨Z1658,Z6674,Z1658,Z1658⟩,⟨(R u120 Z2795 120),(R (R Z7236 u10 10) u74 74),(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3810⟩⟩,⟨⟨⟨Z183,(R Z4216 u36 36),Z183,Z183⟩,⟨(R u21 Z1151 21),(R Z5457 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2233 44),(R (R Z6902 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3106 57),Z7439,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4672,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z5970,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2433 u103 103),Z7032,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u120 Z3298 120),Z7703,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z768,(R (R (R Z4816 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1551,(R Z6318 u104 104),Z1551,Z1551⟩,⟨Z2632,Z7162,Z2632,Z2632⟩,Z3563⟩,⟨⟨Z936,(R Z5014 u36 36),Z936,Z936⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6749 u10 10) u74 74),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2889 120),(R (R Z7264 u10 10) u74 74),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5125,Z1005,Z1005⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6798 u104 104),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2937 121),(R Z7299 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z298,Z4374,Z298,Z298⟩,⟨Z1229,Z5591,Z1229,Z1229⟩,⟨Z2345,Z6934,Z2345,Z2345⟩,⟨Z3192,Z7480,Z3192,Z3192⟩⟩,⟨⟨Z679,(R (R Z4754 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1430 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2453 44),Z7065,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3355,Z7793,Z3355,Z3355⟩⟩,⟨⟨Z804,(R (R Z4848 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1598 91),Z6582,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2684 120),(R (R Z7188 u10 10) u74 74),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4024 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1034,Z5177,Z1034,Z1034⟩,⟨(R u121 Z2106 121),Z6854,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7366,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4520,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5718,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2370,Z6973,Z2370,Z2370⟩,⟨Z3219,(R Z7542 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z713,(R (R Z4781 u8 8) u72 72),Z713,Z713⟩,⟨Z1503,Z6166,Z1503,Z1503⟩,⟨(R u121 Z2529 121),Z7090,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3456,(R Z7815 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4869 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1644,(R Z6618 u104 104),Z1644,Z1644⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R Z7210 u10 10) u74 74),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4132 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,Z5354,Z1137,Z1137⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z582,(R Z4572 u36 36),Z582,Z582⟩,⟨(R u91 Z1379 91),(R Z5780 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2411,(R Z7012 u104 104),Z2411,Z2411⟩,⟨Z3268,Z7656,Z3268,Z3268⟩⟩,⟨⟨Z752,(R (R (R Z4801 u8 8) u22 22) u72 72),Z752,Z752⟩,⟨Z1537,(R (R Z6220 u10 10) u74 74),Z1537,Z1537⟩,⟨(R Z2590 u98 98),Z7142,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3517⟩,⟨⟨Z922,(R (R Z4901 u8 8) u72 72),Z922,Z922⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6698,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2806,(R (R Z7242 u10 10) u74 74),Z2806,Z2806⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4272,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1173,(R (R Z5464 u22 22) u36 36),Z1173,Z1173⟩,⟨(R u44 Z2242 44),(R (R Z6908 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3136 121),Z7456,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,Z4722,Z647,Z647⟩,⟨(R u27 Z1396 27),Z5996,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2437,(R (R Z7039 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3303,(R Z7771 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z773,(R (R Z4825 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1560 27),(R Z6370 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2642,Z7166,Z2642,Z2642⟩,Z3570⟩,⟨⟨(R u91 Z964 91),Z5026,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6755 u10 10) u74 74),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2896 120),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1893 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7281 u10 10) u74 74),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4314 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,(R (R Z5470 u22 22) u36 36),Z1184,Z1184⟩,⟨(R u101 Z2310 101),(R (R Z6914 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),(R Z7462 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z657,Z4732,Z657,Z657⟩,⟨(R u27 Z1403 27),Z6030,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2442 44),(R (R Z7047 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u120 Z3308 120),Z7782,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z778,(R (R Z4832 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1571 27),Z6458,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2651,Z7172,Z2651,Z2651⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4000 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5140,Z1018,Z1018⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6823,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u121 Z2942 121),Z7314,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4428,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1238,Z5636,Z1238,Z1238⟩,⟨(R (R Z2354 u38 38) u45 45),Z6941,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨Z3201,Z7485,Z3201,Z3201⟩⟩,⟨⟨Z687,(R (R Z4759 u8 8) u72 72),Z687,Z687⟩,⟨(R u21 Z1461 21),Z6122,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2471,Z7076,Z2471,Z2471⟩,⟨Z3376,(R Z7804 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z813,(R (R Z4857 u8 8) u72 72),Z813,Z813⟩,⟨Z1620,Z6592,Z1620,Z1620⟩,⟨(R u120 Z2690 120),(R (R Z7196 u10 10) u74 74),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4042 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z5196,Z1039,Z1039⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6860 u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2976 121),(R Z7374 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1331 u10 10),Z5737,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2377,Z6983,Z2377,Z2377⟩,⟨Z3245,Z7553,Z3245,Z3245⟩⟩,⟨⟨Z721,(R (R Z4786 u8 8) u72 72),Z721,Z721⟩,⟨Z1512,(R (R Z6185 u10 10) u74 74),Z1512,Z1512⟩,⟨(R u34 Z2553 34),Z7109,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3472,Z7836,Z3472,Z3472⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4880 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1651,(R Z6625 u104 104),Z1651,Z1651⟩,⟨(R u120 Z2781 120),(R (R Z7227 u10 10) u74 74),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4154,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),(R Z5431 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2221 u108 108),Z6895,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u44 Z3069 44),Z7425,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4644,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z5805,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,Z7023,Z2420,Z2420⟩,⟨Z3277,(R Z7664 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z758,(R (R (R Z4807 u8 8) u22 22) u72 72),Z758,Z758⟩,⟨Z1543,(R Z6262 u104 104),Z1543,Z1543⟩,⟨Z2600,(R Z7148 u104 104),Z2600,Z2600⟩,Z3525⟩,⟨⟨Z929,(R Z4954 u22 22),Z929,Z929⟩,⟨(R u39 Z1782 39),Z6729,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u120 Z2837 120),(R (R Z7247 u10 10) u74 74),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R Z5091 u22 22),Z985,Z985⟩,⟨(R u101 Z1902 101),Z6774,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2929 57),(R (R Z7285 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4330 u22 22) u36 36),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1196 u85 85),(R Z5491 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),Z6921,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,(R Z7466 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z668,(R (R Z4740 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1423 91),Z6068,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2446 44),(R (R Z7051 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3322,Z7786,Z3322,Z3322⟩⟩,⟨⟨Z793,(R (R (R Z4839 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u91 Z1585 91),Z6478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7179 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4008 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,Z5146,Z1026,Z1026⟩,⟨(R u39 (R u37 Z1974 37) 39),Z6833,(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨Z2946,Z7334,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),Z4464,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1248 u72 72),(R Z5663 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2359,Z6945,Z2359,Z2359⟩,⟨Z3205,Z7516,Z3205,Z3205⟩⟩,⟨⟨Z700,(R (R Z4765 u8 8) u72 72),Z700,Z700⟩,⟨(R Z1494 u85 85),(R Z6138 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2485 u104 104),Z7080,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3425,(R Z7808 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z822,(R (R (R Z4861 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1629,(R Z6606 u104 104),Z1629,Z1629⟩,⟨(R u101 Z2729 101),(R (R Z7200 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5247,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6873,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7384,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u74 74),(R Z5755 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2381,Z7004,Z2381,Z2381⟩,⟨Z3259,Z7562,Z3259,Z3259⟩⟩,⟨⟨Z726,(R (R Z4792 u8 8) u72 72),Z726,Z726⟩,⟨(R Z1524 u22 22),(R (R Z6198 u10 10) u74 74),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u34 Z2560 34),Z7116,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3491,Z7844,Z3491,Z3491⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4886 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1655,Z6654,Z1655,Z1655⟩,⟨(R u120 Z2792 120),(R (R Z7233 u10 10) u74 74),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3792⟩⟩,⟨⟨⟨Z176,Z4178,Z176,Z176⟩,⟨(R Z1146 u85 85),(R (R Z5444 u22 22) u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2227 44),Z6899,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3101 u108 108),Z7432,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4664,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),Z5852,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2429 u103 103),Z7029,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3293,Z7699,Z3293,Z3293⟩⟩,⟨⟨Z764,(R (R Z4813 u8 8) u72 72),Z764,Z764⟩,⟨Z1548,Z6294,Z1548,Z1548⟩,⟨Z2626,Z7158,Z2626,Z2626⟩,Z3546⟩,⟨⟨Z933,Z5010,Z933,Z933⟩,⟨(R Z1814 u103 103),Z6744,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2858 u103 103),(R (R Z7261 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z5115,Z1001,Z1001⟩,⟨(R u101 Z1940 101),Z6787,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2933 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4362 u22 22),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5508 u22 22),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2329,Z6929,Z2329,Z2329⟩,⟨Z3178,Z7476,Z3178,Z3178⟩⟩,⟨⟨Z673,(R (R Z4749 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1427 91),Z6093,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,Z7059,Z2450,Z2450⟩,⟨Z3351,Z7790,Z3351,Z3351⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4844 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R Z6572 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2679 120),(R (R Z7184 u10 10) u74 74),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4016 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1030,(R Z5155 u36 36),Z1030,Z1030⟩,⟨(R u121 Z2096 121),Z6851,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R Z7362 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5709 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,Z6955,Z2367,Z2367⟩,⟨Z3209,Z7537,Z3209,Z3209⟩⟩,⟨⟨Z707,(R (R Z4775 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1499 u85 85),Z6154,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7086,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3446,(R Z7812 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R Z6614 u104 104),Z1641,Z1641⟩,⟨(R u101 Z2740 101),(R (R Z7206 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z5292,Z1134,Z1134⟩,⟨(R u44 Z2175 44),Z6877,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7393,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z570,(R Z4560 u36 36),Z570,Z570⟩,⟨(R Z1358 u74 74),(R Z5773 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2392,Z7008,Z2392,Z2392⟩,⟨Z3264,(R Z7652 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z747,(R (R Z4797 u8 8) u72 72),Z747,Z747⟩,⟨Z1532,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1532,Z1532⟩,⟨Z2585,Z7139,Z2585,Z2585⟩,⟨Z3510,Z7849,Z3510,Z3510⟩⟩,⟨⟨Z918,(R (R Z4891 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6680,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2797,(R (R Z7237 u10 10) u74 74),Z2797,Z2797⟩,Z3811⟩⟩,⟨⟨⟨Z187,Z4220,Z187,Z187⟩,⟨(R u21 Z1152 21),(R Z5461 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2235 44),(R (R Z6903 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3112 57),Z7440,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4688,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z5974,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2434 u103 103),Z7034,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u120 Z3299 120),Z7718,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z770,(R (R Z4819 u8 8) u72 72),Z770,Z770⟩,⟨Z1552,Z6354,Z1552,Z1552⟩,⟨Z2633,Z7163,Z2633,Z2633⟩,Z3564⟩,⟨⟨(R u27 Z941 27),Z5021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z6750 u10 10) u74 74),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2890 120),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5127,Z1008,Z1008⟩,⟨(R u39 (R u37 Z1960 37) 39),Z6800,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 Z2938 121),Z7301,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z300,Z4380,Z300,Z300⟩,⟨(R u120 Z1231 120),Z5596,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2348,Z6935,Z2348,Z2348⟩,⟨Z3193,Z7481,Z3193,Z3193⟩⟩,⟨⟨Z680,(R (R Z4755 u8 8) u72 72),Z680,Z680⟩,⟨Z1446,(R (R Z6103 u10 10) u74 74),Z1446,Z1446⟩,⟨(R u44 Z2454 44),Z7068,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3359,Z7794,Z3359,Z3359⟩⟩,⟨⟨Z806,(R (R (R Z4849 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1606,Z6584,Z1606,Z1606⟩,⟨(R u120 Z2685 120),(R (R Z7190 u10 10) u74 74),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4028 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5178,Z1035,Z1035⟩,⟨(R u121 Z2109 121),Z6855,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),Z7367,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z534,Z4524,Z534,Z534⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5723,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2371,(R Z6974 u104 104),Z2371,Z2371⟩,⟨Z3233,(R Z7543 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z717,(R (R Z4782 u8 8) u72 72),Z717,Z717⟩,⟨Z1504,Z6168,Z1504,Z1504⟩,⟨(R u121 Z2532 121),Z7091,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3463,(R Z7816 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4870 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1646,(R Z6619 u104 104),Z1646,Z1646⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R Z7211 u10 10) u74 74),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,(R Z5375 u36 36),Z1138,Z1138⟩,⟨Z2214,Z6889,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4580 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1380 91),Z5789,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2412,(R Z7013 u104 104),Z2412,Z2412⟩,⟨Z3270,Z7658,Z3270,Z3270⟩⟩,⟨⟨Z753,(R (R (R Z4802 u8 8) u22 22) u72 72),Z753,Z753⟩,⟨Z1538,(R (R Z6222 u10 10) u74 74),Z1538,Z1538⟩,⟨(R Z2591 u98 98),Z7143,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3519⟩,⟨⟨Z923,(R (R Z4902 u8 8) u72 72),Z923,Z923⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6714 u10 10) u74 74),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2824,(R (R Z7243 u10 10) u74 74),Z2824,Z2824⟩,Z3817⟩⟩,⟨⟨⟨Z191,(R Z4276 u36 36),Z191,Z191⟩,⟨Z1180,(R (R Z5465 u22 22) u36 36),Z1180,Z1180⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3137 121),Z7457,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z648,Z4724,Z648,Z648⟩,⟨(R u27 Z1397 27),(R Z5998 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2438,(R (R Z7041 u10 10) u74 74),Z2438,Z2438⟩,⟨(R u120 Z3304 120),(R Z7772 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z774,(R (R Z4826 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1564 27),Z6378,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2644,Z7167,Z2644,Z2644⟩,Z3572⟩,⟨⟨(R u91 Z967 91),Z5029,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z6756 u10 10) u74 74) u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2898 120),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z5083,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),(R (R Z6762 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7282 u10 10) u74 74),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4320 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,(R (R Z5471 u22 22) u36 36),Z1193,Z1193⟩,⟨(R u101 Z2311 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),(R Z7463 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z660,(R (R Z4733 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1404 27),(R (R Z6034 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,(R (R Z7048 u10 10) u74 74),Z2443,Z2443⟩,⟨(R u120 Z3310 120),Z7783,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z783,(R (R Z4835 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1572 27),(R Z6462 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2656,(R (R Z7173 u10 10) u74 74),Z2656,Z2656⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5141,Z1019,Z1019⟩,⟨(R u39 (R u37 Z1971 37) 39),Z6824,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u121 Z2943 121),Z7315,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4432 u36 36),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 Z1240 120),Z5654,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2355 u38 38),Z6942,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3202,Z7488,Z3202,Z3202⟩⟩,⟨⟨Z691,(R (R Z4760 u8 8) u72 72),Z691,Z691⟩,⟨(R u21 Z1467 21),Z6126,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2477,Z7077,Z2477,Z2477⟩,⟨Z3378,(R Z7805 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z815,(R (R Z4858 u8 8) u72 72),Z815,Z815⟩,⟨Z1621,Z6598,Z1621,Z1621⟩,⟨(R u120 Z2691 120),(R (R Z7197 u10 10) u74 74),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4044 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1040,Z5199,Z1040,Z1040⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6862 u104 104),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2977 121),(R Z7375 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4542,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z5745,Z1344,Z1344⟩,⟨Z2378,Z6986,Z2378,Z2378⟩,⟨Z3247,Z7557,Z3247,Z3247⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4787 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,(R (R Z6186 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2554,(R Z7110 u104 104),Z2554,Z2554⟩,⟨Z3473,Z7838,Z3473,Z3473⟩⟩,⟨⟨Z883,(R (R Z4882 u8 8) u72 72),Z883,Z883⟩,⟨Z1652,(R Z6626 u104 104),Z1652,Z1652⟩,⟨(R u120 Z2783 120),(R (R Z7229 u10 10) u74 74),(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4156,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),(R Z5432 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2222,Z6896,Z2222,Z2222⟩,⟨Z3074,(R Z7426 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4648,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),Z5820,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,Z7024,Z2421,Z2421⟩,⟨Z3280,Z7674,Z3280,Z3280⟩⟩,⟨⟨Z759,(R (R (R Z4810 u8 8) u22 22) u72 72),Z759,Z759⟩,⟨Z1545,(R Z6263 u104 104),Z1545,Z1545⟩,⟨Z2616,(R Z7149 u104 104),Z2616,Z2616⟩,Z3539⟩,⟨⟨Z930,(R Z4957 u22 22),Z930,Z930⟩,⟨Z1799,(R (R Z6731 u10 10) u74 74),Z1799,Z1799⟩,⟨(R u120 Z2839 120),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z3978 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z989,(R Z5093 u22 22),Z989,Z989⟩,⟨(R u101 Z1903 101),Z6781,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2930 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4336 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1201,(R Z5492 u22 22),Z1201,Z1201⟩,⟨(R u101 Z2320 101),Z6923,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,(R Z7467 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z669,(R (R (R Z4741 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨(R u91 Z1424 91),(R Z6070 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2447 44),(R (R Z7052 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3326,Z7787,Z3326,Z3326⟩⟩,⟨⟨Z796,(R (R Z4840 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1586 91),Z6498,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R (R Z7180 u10 10) u74 74) u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3598⟩⟩,⟨⟨⟨Z35,(R (R (R Z4010 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨Z1027,Z5147,Z1027,Z1027⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6834,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7335 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4468,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5674,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2362,Z6947,Z2362,Z2362⟩,⟨Z3206,(R Z7531 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z701,(R (R Z4766 u8 8) u72 72),Z701,Z701⟩,⟨(R Z1495 u85 85),(R Z6140 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7081,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3441,(R Z7809 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1631,(R Z6608 u104 104),Z1631,Z1631⟩,⟨(R u101 Z2732 101),(R (R Z7201 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5252,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6874,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2981 121),Z7385,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4550,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,(R Z5759 u36 36),Z1355,Z1355⟩,⟨Z2382,Z7005,Z2382,Z2382⟩,⟨Z3260,Z7563,Z3260,Z3260⟩⟩,⟨⟨Z728,(R (R Z4793 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1526 u22 22),(R (R (R Z6201 u10 10) u74 74) u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2563,Z7119,Z2563,Z2563⟩,⟨Z3495,Z7845,Z3495,Z3495⟩⟩,⟨⟨Z910,(R (R Z4887 u8 8) u72 72),Z910,Z910⟩,⟨Z1656,Z6656,Z1656,Z1656⟩,⟨(R u120 Z2793 120),(R (R Z7234 u10 10) u74 74),(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3794⟩⟩,⟨⟨⟨Z177,Z4204,Z177,Z177⟩,⟨Z1148,(R Z5452 u22 22),Z1148,Z1148⟩,⟨(R u44 Z2229 44),Z6900,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3102 u108 108),Z7435,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z621,Z4666,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5958,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2430 u103 103),Z7030,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u120 Z3295 120),Z7700,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z765,(R (R Z4814 u8 8) u72 72),Z765,Z765⟩,⟨Z1549,Z6314,Z1549,Z1549⟩,⟨Z2627,Z7159,Z2627,Z2627⟩,Z3547⟩,⟨⟨Z934,Z5011,Z934,Z934⟩,⟨(R Z1817 u103 103),Z6747,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2886 120),(R (R Z7262 u10 10) u74 74),(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5116,Z1002,Z1002⟩,⟨(R u101 Z1941 101),Z6792,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),Z7296,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4366 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5544 u36 36),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2341,Z6931,Z2341,Z2341⟩,⟨Z3180,Z7477,Z3180,Z3180⟩⟩,⟨⟨Z674,(R (R Z4752 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1428 91),Z6095,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,(R Z7060 u104 104),Z2451,Z2451⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4846 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z6578,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2680 120),(R (R Z7185 u10 10) u74 74),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4020 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z5158,Z1031,Z1031⟩,⟨(R u121 Z2100 121),Z6852,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7364,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4512,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,Z6956,Z2368,Z2368⟩,⟨Z3210,(R Z7540 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z711,(R (R Z4776 u8 8) u72 72),Z711,Z711⟩,⟨Z1500,Z6158,Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R Z7087 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3447,(R Z7813 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,(R Z6616 u104 104),Z1642,Z1642⟩,⟨(R Z2748 u85 85),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R (R Z5317 u22 22) u36 36),Z1135,Z1135⟩,⟨(R u44 Z2179 44),(R (R Z6884 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7394,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4564 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1377 27),(R Z5774 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z7010 u104 104),Z2401,Z2401⟩,⟨Z3265,Z7654,Z3265,Z3265⟩⟩,⟨⟨Z749,(R (R (R Z4799 u8 8) u22 22) u72 72),Z749,Z749⟩,⟨Z1534,(R (R Z6214 u10 10) u74 74),Z1534,Z1534⟩,⟨(R Z2588 u98 98),Z7140,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3512,Z7851,Z3512,Z3512⟩⟩,⟨⟨Z920,(R (R Z4892 u8 8) u72 72),Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6682,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2799,(R (R Z7239 u10 10) u74 74),Z2799,Z2799⟩,Z3813⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4252,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1158,(R Z5462 u22 22),Z1158,Z1158⟩,⟨(R u44 Z2236 44),(R (R Z6905 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3118 57),(R Z7453 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4700,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨Z2435,(R (R Z7037 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3300,Z7728,Z3300,Z3300⟩⟩,⟨⟨Z771,(R (R Z4823 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1554 27),Z6358,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7164,Z2639,Z2639⟩,Z3566⟩,⟨⟨(R u27 Z945 27),Z5022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6752 u10 10) u74 74),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u120 Z2892 120),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3994 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1011,(R Z5128 u36 36),Z1011,Z1011⟩,⟨(R u39 (R u37 Z1961 37) 39),Z6801,(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 Z2939 121),Z7302,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4384 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1232,Z5599,Z1232,Z1232⟩,⟨(R (R Z2350 u38 38) u45 45),Z6937,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨Z3198,Z7482,Z3198,Z3198⟩⟩,⟨⟨Z681,(R (R Z4756 u8 8) u72 72),Z681,Z681⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨Z2455,Z7071,Z2455,Z2455⟩,⟨Z3372,Z7795,Z3372,Z3372⟩⟩,⟨⟨Z807,(R (R Z4852 u8 8) u72 72),Z807,Z807⟩,⟨Z1608,Z6586,Z1608,Z1608⟩,⟨(R u120 Z2686 120),(R (R Z7191 u10 10) u74 74),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4032 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5180,Z1036,Z1036⟩,⟨Z2112,(R Z6857 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R Z7371 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4526,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5730,Z1307,Z1307⟩,⟨Z2374,Z6977,Z2374,Z2374⟩,⟨Z3234,(R Z7544 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4783 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1506,(R (R Z6174 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2537,Z7092,Z2537,Z2537⟩,⟨Z3465,(R Z7817 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4873 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,(R Z6620 u104 104),Z1648,Z1648⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R Z7212 u10 10) u74 74),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z5376 u36 36),Z1139,Z1139⟩,⟨(R Z2217 u108 108),Z6890,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7406,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4584 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1381 91),Z5790,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R Z7014 u104 104),Z2414,Z2414⟩,⟨Z3271,(R Z7661 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z754,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z754,Z754⟩,⟨Z1539,(R (R Z6226 u10 10) u74 74),Z1539,Z1539⟩,⟨(R Z2592 u98 98),Z7144,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3521⟩,⟨⟨Z924,(R (R Z4903 u8 8) u72 72),Z924,Z924⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6719,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u120 Z2833 120),(R (R Z7244 u10 10) u74 74),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4288,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1181,(R (R Z5466 u22 22) u36 36),Z1181,Z1181⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6911 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7458,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z650,Z4726,Z650,Z650⟩,⟨(R u27 Z1398 27),Z6014,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2439,(R (R Z7042 u10 10) u74 74),Z2439,Z2439⟩,⟨(R u120 Z3305 120),(R Z7773 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z775,(R (R Z4827 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1565 27),Z6385,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2645,Z7168,Z2645,Z2645⟩,Z3574⟩,⟨⟨(R u91 Z970 91),Z5033,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2900 120),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z5085,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),(R (R Z6763 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7283 u10 10) u74 74),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z247,(R Z4322 u22 22),Z247,Z247⟩,⟨Z1194,(R (R Z5472 u22 22) u36 36),Z1194,Z1194⟩,⟨(R u101 Z2313 101),(R (R Z6916 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),(R Z7464 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z665,(R (R (R Z4736 u8 8) u22 22) u72 72),Z665,Z665⟩,⟨(R u91 Z1421 91),Z6065,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R (R Z7049 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3313,Z7784,Z3313,Z3313⟩⟩,⟨⟨Z784,(R (R Z4836 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1580 91),Z6474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2662,(R (R Z7176 u10 10) u74 74),Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4004 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z5143,Z1021,Z1021⟩,⟨(R u39 (R u37 Z1972 37) 39),Z6825,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u121 Z2944 121),Z7316,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4436,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u120 Z1242 120),Z5655,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2356,Z6943,Z2356,Z2356⟩,⟨Z3203,(R Z7504 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4761 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R (R Z2482 u104 104) u108 108),Z7078,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3380,(R Z7806 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z816,(R (R (R Z4859 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1622,Z6599,Z1622,Z1622⟩,⟨(R u120 Z2692 120),(R (R Z7198 u10 10) u74 74),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4046 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,Z5201,Z1041,Z1041⟩,⟨(R (R Z2164 u98 98) u108 108),Z6869,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7376 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1348,Z5750,Z1348,Z1348⟩,⟨Z2379,(R Z7001 u104 104),Z2379,Z2379⟩,⟨Z3251,Z7558,Z3251,Z3251⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4788 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,(R (R Z6187 u10 10) u74 74),Z1516,Z1516⟩,⟨(R u34 Z2557 34),Z7113,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3475,Z7841,Z3475,Z3475⟩⟩,⟨⟨Z898,(R (R Z4883 u8 8) u72 72),Z898,Z898⟩,⟨Z1653,(R Z6627 u104 104),Z1653,Z1653⟩,⟨(R u120 Z2790 120),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4160,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),(R Z5441 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2224 44),Z6897,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3099 u108 108),Z7428,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4652,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),Z5850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2424,Z7026,Z2424,Z2424⟩,⟨Z3283,Z7678,Z3283,Z3283⟩⟩,⟨⟨Z760,(R (R (R Z4811 u8 8) u22 22) u72 72),Z760,Z760⟩,⟨Z1546,(R Z6264 u104 104),Z1546,Z1546⟩,⟨Z2619,(R Z7150 u104 104),Z2619,Z2619⟩,Z3540⟩,⟨⟨Z931,Z4980,Z931,Z931⟩,⟨(R Z1812 u103 103),Z6736,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2841 120),(R (R Z7259 u10 10) u74 74),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5095 u22 22),Z992,Z992⟩,⟨(R (R u101 Z1904 101) u103 103),Z6782,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2931 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4344 u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1206,(R Z5506 u22 22),Z1206,Z1206⟩,⟨(R u101 Z2322 101),(R Z6924 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,Z7474,Z3173,Z3173⟩⟩,⟨⟨Z670,(R (R Z4744 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1425 91),Z6085,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2448 44),Z7053,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3339,Z7788,Z3339,Z3339⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4842 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),Z6518,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2676,(R (R Z7182 u10 10) u74 74),Z2676,Z2676⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z5148 u36 36),Z1028,Z1028⟩,⟨(R u57 Z2067 57),(R Z6848 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),Z7347,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4472,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5677,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,Z6950,Z2365,Z2365⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩,⟨⟨Z705,(R (R Z4767 u8 8) u72 72),Z705,Z705⟩,⟨Z1496,Z6146,Z1496,Z1496⟩,⟨(R (R Z2487 u104 104) u108 108),Z7083,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3443,(R Z7810 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1635,(R Z6610 u104 104),Z1635,Z1635⟩,⟨(R u101 Z2734 101),(R (R Z7203 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z5265,Z1132,Z1132⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6875,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7387,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨(R Z1356 u74 74),(R Z5771 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2388,Z7006,Z2388,Z2388⟩,⟨Z3262,Z7564,Z3262,Z3262⟩⟩,⟨⟨Z733,(R (R Z4794 u8 8) u72 72),Z733,Z733⟩,⟨Z1527,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1527,Z1527⟩,⟨Z2574,Z7124,Z2574,Z2574⟩,⟨Z3496,Z7846,Z3496,Z3496⟩⟩,⟨⟨Z911,(R (R Z4888 u8 8) u72 72),Z911,Z911⟩,⟨Z1657,Z6670,Z1657,Z1657⟩,⟨(R u120 Z2794 120),(R (R Z7235 u10 10) u74 74),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3799⟩⟩,⟨⟨⟨Z182,Z4212,Z182,Z182⟩,⟨(R u21 Z1149 21),(R (R Z5454 u22 22) u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2230 44),(R (R Z6901 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3103 u108 108),Z7438,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4668,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z5962 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2432 u103 103),Z7031,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3297,Z7701,Z3297,Z3297⟩⟩,⟨⟨Z766,(R (R Z4815 u8 8) u72 72),Z766,Z766⟩,⟨Z1550,Z6316,Z1550,Z1550⟩,⟨Z2630,Z7161,Z2630,Z2630⟩,Z3550⟩,⟨⟨Z935,(R Z5012 u36 36),Z935,Z935⟩,⟨Z1854,(R (R Z6748 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u120 Z2887 120),(R (R Z7263 u10 10) u74 74),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3988 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z5124,Z1003,Z1003⟩,⟨(R (R Z1957 u98 98) u104 104),Z6797,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2935 121),Z7298,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4368 u22 22),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5545 u36 36),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2342,Z6932,Z2342,Z2342⟩,⟨Z3181,Z7478,Z3181,Z3181⟩⟩,⟨⟨Z675,(R (R (R Z4753 u8 8) u22 22) u72 72),Z675,Z675⟩,⟨(R u91 Z1429 91),(R (R Z6101 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2452 44),Z7064,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3353,Z7792,Z3353,Z3353⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4847 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z6580,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2683,(R (R Z7187 u10 10) u74 74),Z2683,Z2683⟩,Z3616⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4022 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1032,Z5175,Z1032,Z1032⟩,⟨(R u121 Z2102 121),Z6853,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z7365,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4516 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2369,Z6957,Z2369,Z2369⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z712,(R (R Z4777 u8 8) u72 72),Z712,Z712⟩,⟨Z1501,Z6162,Z1501,Z1501⟩,⟨(R u121 Z2525 121),Z7089,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3449,(R Z7814 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z830,(R (R Z4868 u8 8) u72 72),Z830,Z830⟩,⟨Z1643,(R Z6617 u104 104),Z1643,Z1643⟩,⟨Z2753,(R (R Z7209 u10 10) u74 74),Z2753,Z2753⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R Z5320 u22 22),Z1136,Z1136⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7395,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4568 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1378 91),(R Z5776 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u39 Z2402 39),(R Z7011 u104 104),(R u39 Z2402 39),(R u39 Z2402 39)⟩,⟨Z3267,Z7655,Z3267,Z3267⟩⟩,⟨⟨Z751,(R (R (R Z4800 u8 8) u22 22) u72 72),Z751,Z751⟩,⟨Z1535,(R (R Z6218 u10 10) u74 74),Z1535,Z1535⟩,⟨Z2589,Z7141,Z2589,Z2589⟩,Z3515⟩,⟨⟨Z921,(R (R Z4896 u8 8) u72 72),Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6688,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2804,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2804,Z2804⟩,Z3814⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4256 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1164 21),(R Z5463 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2239 44),(R (R Z6906 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3132 121),Z7455,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z645,Z4704,Z645,Z645⟩,⟨(R u27 Z1395 27),Z5986,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2436 44),(R (R Z7038 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u120 Z3301 120),(R Z7770 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z772,(R (R Z4824 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1558 27),Z6366,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2641,Z7165,Z2641,Z2641⟩,Z3568⟩,⟨⟨(R u27 Z954 27),Z5023,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6753 u10 10) u74 74),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2894 120),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3996 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z5136,Z1013,Z1013⟩,⟨(R u39 (R u37 Z1962 37) 39),Z6820,(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 Z2940 121),Z7304,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4412,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 Z1234 120),Z5600,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R Z2351 u38 38) u45 45),(R Z6938 u104 104),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨Z3199,Z7483,Z3199,Z3199⟩⟩,⟨⟨Z685,(R (R Z4757 u8 8) u72 72),Z685,Z685⟩,⟨(R u21 Z1449 21),Z6110,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2464,Z7073,Z2464,Z2464⟩,⟨Z3373,Z7796,Z3373,Z3373⟩⟩,⟨⟨Z809,(R (R Z4853 u8 8) u72 72),Z809,Z809⟩,⟨Z1609,Z6588,Z1609,Z1609⟩,⟨Z2687,(R (R Z7193 u10 10) u74 74),Z2687,Z2687⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z5184,Z1037,Z1037⟩,⟨Z2117,(R Z6858 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7372 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4528,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨Z2375,Z6978,Z2375,Z2375⟩,⟨Z3236,(R Z7545 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1507,(R (R Z6176 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2541,Z7093,Z2541,Z2541⟩,⟨Z3469,Z7833,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4874 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,(R Z6622 u104 104),Z1649,Z1649⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7213 u10 10) u74 74),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4150 u36 36),Z141,Z141⟩,⟨Z1140,(R Z5377 u36 36),Z1140,Z1140⟩,⟨(R Z2219 u108 108),Z6892,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7407,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z596,Z4592,Z596,Z596⟩,⟨(R u91 Z1382 91),Z5793,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,(R Z7015 u104 104),Z2415,Z2415⟩,⟨Z3274,(R Z7662 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z755,(R (R (R Z4804 u8 8) u22 22) u72 72),Z755,Z755⟩,⟨Z1540,(R (R Z6230 u10 10) u74 74),Z1540,Z1540⟩,⟨(R Z2593 u98 98),(R Z7146 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3522⟩,⟨⟨Z926,(R Z4906 u22 22),Z926,Z926⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6722,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u120 Z2834 120),(R (R Z7245 u10 10) u74 74),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3830⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4304,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1182,(R (R Z5467 u22 22) u36 36),Z1182,Z1182⟩,⟨(R u101 Z2304 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),Z7459,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z651,Z4728,Z651,Z651⟩,⟨(R u27 Z1399 27),Z6016,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2440 44),(R (R Z7044 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3306,(R Z7774 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z776,(R (R (R Z4828 u8 8) u36 36) u72 72),Z776,Z776⟩,⟨(R u27 Z1566 27),Z6387,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2647,Z7169,Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u91 Z971 91),Z5039,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R (R Z6759 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2903 120),(R (R Z7279 u10 10) u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26448 ok26448)
