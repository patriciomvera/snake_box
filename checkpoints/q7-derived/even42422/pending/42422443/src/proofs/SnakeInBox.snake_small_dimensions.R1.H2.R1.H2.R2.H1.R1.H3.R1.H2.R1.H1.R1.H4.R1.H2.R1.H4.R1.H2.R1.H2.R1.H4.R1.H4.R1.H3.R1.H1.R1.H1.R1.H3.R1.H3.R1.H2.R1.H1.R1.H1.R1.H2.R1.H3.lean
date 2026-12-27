import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s15511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 103363220307976) (lf 57349) (lf 57349)) (lf 130303739076749) (lf 8855486620552901755048) (lf 117658348077086)) (node (node (lf 1215997189164187654) (lf 96767358402586) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1531963) (lf 2040055) (lf 5829873772398985314328)) (node (node (lf 51131384569869) (lf 127555966140476) (lf 51131384569869) (lf 51131384569869)) (lf 680003) (lf 3178761) (lf 8265105209906579554348)) (node (lf 8412490009117514285188) (lf 138553297895580) (lf 3195229) (lf 12013600776))) (node (node (node (lf 1335443) (lf 8117261023746805940236) (lf 1335443) (lf 1335443)) (lf 132504104607917) (lf 138554371768492) (lf 125355869110316)) (node (node (lf 14429659287) (lf 84669778083866) (lf 14429659287) (lf 14429659287)) (lf 68723839311901) (lf 17114816699) (lf 8412526029114077249560)) (node (node (lf 18144022421519) (lf 15838576734) (lf 18144022421519) (lf 18144022421519)) (lf 14430150867) (lf 3326223) (lf 9150539925943575281722)) (node (lf 97318121824393) (lf 6510338081) (lf 3244397) (lf 11812134960))) (node (node (node (lf 2617368583) (lf 140746884644876) (lf 2617368583) (lf 2617368583)) (lf 9002857885867424759972) (lf 111830139851395718072385586) (lf 139650862661696)) (node (node (lf 101165338640520) (lf 129753110380576) (lf 101165338640520) (lf 101165338640520)) (lf 4228243487) (lf 9445872513900345131196) (lf 7822176178857304195102)) (node (lf 10625756967207516209176) (lf 8120885333) (lf 3260709) (lf 1117015866312949856)) (node (lf 12483674284) (lf 59930430971941) (lf 3219847) (lf 15570231400))) (node (node (node (lf 900812294652502150) (lf 11811553294) (lf 900812294652502150) (lf 900812294652502150)) (lf 2023591) (lf 8389599349) (lf 139652339056726)) (node (node (lf 33537319477275) (lf 140748495257636) (lf 33537319477275) (lf 33537319477275)) (lf 70922862469153) (lf 70927023611969) (lf 1035937876733116456)) (node (lf 55528894341157) (lf 1810525) (lf 3350935) (lf 9150612004428334268512)) (node (lf 11879686285) (lf 135255434215590) (lf 1144050653250650179) (lf 74773099036680)))) (node (node (node (node (lf 155655) (lf 9127575560) (lf 155655) (lf 155655)) (lf 61026184060943) (lf 1941613) (lf 16107421726)) (node (node (lf 221203) (lf 8560136011600552755226) (lf 221203) (lf 221203)) (lf 12685107355) (lf 2039929) (lf 900805697581842456)) (node (node (lf 103914386186381) (lf 14764703814) (lf 103914386186381) (lf 103914386186381)) (lf 1468229558381068294) (lf 3326217) (lf 9150611975841031946284)) (node (lf 11745435815) (lf 69825498701855) (lf 3211615) (lf 12013633548))) (node (node (node (lf 73733) (lf 90169349013516) (lf 73733) (lf 73733)) (lf 1080969475564880044) (lf 1648386740300103726) (lf 139649520484396)) (node (node (lf 14429708439) (lf 90170691190816) (lf 14429708439) (lf 14429708439)) (lf 139101174472891) (lf 70926889492541) (lf 1117002668952191000)) (node (node (lf 105014166282395) (lf 15570157672) (lf 105014166282395) (lf 105014166282395)) (lf 761941) (lf 3277077) (lf 1008916280579457088)) (node (lf 128104984289445) (lf 70925010313249) (lf 3211631) (lf 1044938479656304700))) (node (node (node (lf 1122313) (lf 990868891218182156) (lf 1122313) (lf 1122313)) (lf 93696104730989123072213014) (lf 2007251) (lf 1966280)) (node (node (lf 85232590831888008332066826) (lf 8560280130087163756576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575599) (lf 2089087) (lf 8264916051025648255006)) (node (lf 123705863938201) (lf 8120885273) (lf 3178801) (lf 1117019164847833190)) (node (lf 33538393350181) (lf 134706081079461) (lf 3441021) (lf 1062970465587003443))) (node (node (node (lf 221195) (lf 14764703758) (lf 221195) (lf 221195)) (lf 4362543145) (lf 16712114405) (lf 138553498501216)) (node (node (lf 6241361947) (lf 11811733552) (lf 6241361947) (lf 6241361947)) (lf 106115557105825) (lf 70926620958785) (lf 8412679160297501147176)) (node (lf 88255274414894044026257412) (lf 68725987057693) (lf 3227975) (lf 1117024664016584800)) (node (lf 15906218149) (lf 66527500754985) (lf 105563317338136) (lf 6493974564656153624584)))) (node (node (node (node (lf 286739) (lf 140746616209416) (lf 286739) (lf 286739)) (lf 12819243183) (lf 1639378441399517228) (lf 13423149096)) (node (node (lf 10182981046451145162756) (lf 10335535130) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 9224227824150620029082) (lf 9445854497302812360888) (lf 6346391613663047041048)) (node (node (lf 121506840682637) (lf 901190) (lf 121506840682637) (lf 121506840682637)) (lf 876611) (lf 3260685) (lf 8264979113515059462196)) (node (lf 8486285992611741450374) (lf 12913153249393756520478) (lf 3318163) (lf 135800021565466))) (node (node (node (lf 303109) (lf 103363488743436) (lf 303109) (lf 303109)) (lf 483379) (lf 17248952557) (lf 116560715481146)) (node (node (lf 270361) (lf 96767761055776) (lf 270361) (lf 270361)) (lf 139100906021037) (lf 114852675792889672658288700) (lf 1080980469002698776)) (node (node (lf 104464343359638) (lf 17180917870) (lf 104464343359638) (lf 104464343359638)) (lf 134155184283858) (lf 3244315) (lf 1080987068756918336)) (node (lf 128104984289417) (lf 141302345474209) (lf 3482023) (lf 14764703795))) (node (node (node (lf 9740061028098481635332) (lf 10334978062) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1515671) (lf 2023603) (lf 117661971955796)) (node (node (lf 837756402579759250) (lf 8117360116132747804708) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325087) (lf 1153061709118619838) (lf 8412490009113151242280)) (node (lf 1008911880453079196) (lf 8120967193) (lf 3326257) (lf 9150548947436481200212)) (node (lf 59927477755949) (lf 1099005867797004452) (lf 3211649) (lf 5903588682303826657288))) (node (node (node (lf 1206988891270258698) (lf 901134) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12416622761) (lf 16980549845) (lf 136354743648356)) (node (node (lf 4093911069) (lf 129754184122416) (lf 4093911069) (lf 4093911069)) (lf 141300197630113) (lf 141304224751841) (lf 9372080988917983051816)) (node (lf 125906229436579) (lf 12839492374438441861148) (lf 3162443) (lf 9372063005305799114848)) (node (lf 103915728511141) (lf 1621361843598311464) (lf 125354526933016) (lf 8560009900915381501960)))) (node (node (node (node (lf 1204357) (lf 8707908112678497615880) (lf 1204357) (lf 1204357)) (lf 1369129474381430828) (lf 138554573168868) (lf 136350717116456)) (node (node (lf 2080579607) (lf 140747824168986) (lf 2080579607) (lf 2080579607)) (lf 68723570860085) (lf 8389615707) (lf 8412471985918548705304)) (node (node (lf 990895282853224588) (lf 129757136912476) (lf 990895282853224588) (lf 990895282853224588)) (lf 1974497) (lf 3211535) (lf 1080981570393391156)) (node (lf 57727112224777) (lf 6510338141) (lf 3309929) (lf 12013830180))) (node (node (node (lf 1105927) (lf 9396011020) (lf 1105927) (lf 1105927)) (lf 1466515) (lf 141303419314353) (lf 138550948364346)) (node (node (lf 101715631349897) (lf 10737991712) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472885) (lf 139104664527069) (lf 9150593950447406153752)) (node (lf 10625612834976808796184) (lf 135254360342678) (lf 3211553) (lf 1008923977697722454)) (node (lf 8560118009301034107016) (lf 15504007331) (lf 3408249) (lf 1466462))) (node (node (node (lf 110512261243017) (lf 990879885126008846) (lf 110512261243017) (lf 110512261243017)) (lf 1564839) (lf 1859795) (lf 136353669906516)) (node (node (lf 102265185853586) (lf 120957285662756) (lf 102265185853586) (lf 102265185853586)) (lf 17114325151) (lf 70927023841377) (lf 8265006128515753967656)) (node (lf 1368227) (lf 6376104027) (lf 3359035) (lf 1080989269122383956)) (node (lf 59926403915789) (lf 108203214755541699262988326) (lf 131956428505155) (lf 9445363544462503018504))) (node (node (node (lf 11543879812) (lf 87971265249306) (lf 11543879812) (lf 11543879812)) (lf 16711688377) (lf 16443416757) (lf 16913399932)) (node (node (lf 51131384602653) (lf 8707854091473201627184) (lf 51131384602653) (lf 51131384602653)) (lf 9445602264933595480224) (lf 9482770504547611443392) (lf 8264952087519248678956)) (node (lf 125905692565637) (lf 138553499295956) (lf 3293515) (lf 9372081021903331885156)) (node (lf 130304812916909) (lf 136905372803301) (lf 123155772080156) (lf 90169080578056))))) (node (node (node (node (node (lf 155653) (lf 846751504118808584) (lf 155653) (lf 155653)) (lf 130304812884109) (lf 9150666052579047833768) (lf 123155906297886)) (node (node (lf 1215997190170861578) (lf 103364428267546) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 11585104751533025091634) (lf 2089207) (lf 6420169582758764707864)) (node (node (lf 88521223397517) (lf 129754989428796) (lf 88521223397517) (lf 88521223397517)) (lf 811075) (lf 3211529) (lf 9371909854331165917228)) (node (lf 8412526037914533249156) (lf 69825498701915) (lf 3244381) (lf 9127780360))) (node (node (node (lf 89070240841860) (lf 693631315811188748) (lf 89070240841860) (lf 89070240841860)) (lf 132504104607913) (lf 69826438291503) (lf 126455380754476)) (node (node (lf 10671546515) (lf 8707908122574102265882) (lf 10671546515) (lf 10671546515)) (lf 95509714830349899516968988) (lf 2072701) (lf 963880281621315608)) (node (node (lf 52229017165839) (lf 901214) (lf 52229017165839) (lf 52229017165839)) (lf 14295916691) (lf 3178773) (lf 9298167921729048674362)) (node (lf 128104447402121) (lf 70925010329633) (lf 3260781) (lf 12616958003))) (node (node (node (lf 4764852231) (lf 76972122750988) (lf 4764852231) (lf 4764852231)) (lf 1098981675520925874) (lf 2023669) (lf 15034024032)) (node (node (lf 101165808427144) (lf 10738319392) (lf 101165808427144) (lf 101165808427144)) (lf 8523341871) (lf 9445872513900345000124) (lf 8264898036627138740254)) (node (lf 106113677910169) (lf 5839167513) (lf 3309861) (lf 1035953272043389028)) (node (lf 12483657890) (lf 130307766132963) (lf 3375485) (lf 15839158380))) (node (node (node (lf 900812294652502148) (lf 990888681219162126) (lf 900812294652502148) (lf 900812294652502148)) (lf 9076653869361316282518) (lf 8121131109) (lf 126458870415456)) (node (node (lf 51129505521691) (lf 990882084283973668) (lf 51129505521691) (lf 51129505521691)) (lf 106115691421857) (lf 70926889590881) (lf 131954818482216)) (node (lf 88253503491431971867082756) (lf 68725987057755) (lf 3547567) (lf 9298185957018279116896)) (node (lf 15906250925) (lf 1908841) (lf 86871619387416) (lf 6936669400828223897608)))) (node (node (node (node (lf 286727) (lf 127552476479496) (lf 286727) (lf 286727)) (lf 61026049777679) (lf 68726792429613) (lf 136350046027806)) (node (node (lf 10403111059) (lf 846761399723458586) (lf 10403111059) (lf 10403111059)) (lf 16845873339) (lf 8658034793) (lf 7895909108658213191704)) (node (node (lf 121506572230797) (lf 770118) (lf 121506572230797) (lf 121506572230797)) (lf 12027736550504384708614) (lf 3178765) (lf 9371972904725949218860)) (node (lf 15503532199) (lf 69825364451359) (lf 3244383) (lf 417806))) (node (node (node (lf 2483101701) (lf 8117306059743079727116) (lf 2483101701) (lf 2483101701)) (lf 1080969475564880040) (lf 1648386740300070958) (lf 116559910174766)) (node (node (lf 14429642887) (lf 8117306070738196004896) (lf 14429642887) (lf 14429642887)) (lf 103916399665309) (lf 70926889361469) (lf 7896161310237346398232)) (node (node (lf 855771900802187414) (lf 140753058660456) (lf 855771900802187414) (lf 855771900802187414)) (lf 134155184283858) (lf 3326229) (lf 1035937878343729216)) (node (lf 101716168319113) (lf 8657838113) (lf 3285391) (lf 573491))) (node (node (node (lf 9740061028098481635332) (lf 76973196689420) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1515699) (lf 2007219) (lf 16644636792)) (node (node (lf 85232590957989897477251082) (lf 8707854082677108604960) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12953575583) (lf 70927023726687) (lf 9371720695450234617886)) (node (lf 123708011454617) (lf 8120967253) (lf 3211569) (lf 136355549610104)) (node (lf 26941055082509) (lf 1099008067021611234) (lf 3539325) (lf 1062970466325332060))) (node (node (node (lf 1155085) (lf 770062) (lf 1155085) (lf 1155085)) (lf 3825541145) (lf 16712114389) (lf 139653010145376)) (node (node (lf 33537051025421) (lf 120958090969136) (lf 33537051025421) (lf 33537051025421)) (lf 141300197728433) (lf 14167680482238421467232) (lf 8412724196293774934056)) (node (lf 88255274414894044227608580) (lf 68725718556701) (lf 3260743) (lf 1135039062526099552)) (node (lf 12684992653) (lf 66527500738601) (lf 13423018008) (lf 87970057289736)))) (node (node (node (node (lf 548883) (lf 990866690986786824) (lf 548883) (lf 548883)) (lf 104465417232550) (lf 1639378441399468076) (lf 125355600674856)) (node (node (lf 10182981059645553180690) (lf 127553684439066) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1548349) (lf 1153058410315284664) (lf 8264852997332330070040)) (node (node (lf 121508719763613) (lf 17180917830) (lf 121508719763613) (lf 121508719763613)) (lf 1486246157188874250) (lf 3293453) (lf 900825490670485556)) (node (lf 1384489) (lf 12913288357932669026334) (lf 3342687) (lf 10737836064))) (node (node (node (lf 9463472261) (lf 8117414146134136815628) (lf 9463472261) (lf 9463472261)) (lf 1482931) (lf 141303419347121) (lf 123157785346106)) (node (node (lf 204809) (lf 792721500045443104) (lf 204809) (lf 204809)) (lf 139100906021021) (lf 141304224653533) (lf 9150539907251877609496)) (node (node (lf 104464276209814) (lf 1044956066809086022) (lf 104464276209814) (lf 104464276209814)) (lf 16376365269) (lf 3277083) (lf 9298167925027583557696)) (node (lf 128105521160329) (lf 17248821409) (lf 3424627) (lf 14765416540))) (node (node (node (lf 1188972293469052932) (lf 1062934181702746126) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1564851) (lf 2056419) (lf 123159530176596)) (node (node (lf 86871888846994) (lf 103365099356196) (lf 86871888846994) (lf 86871888846994)) (lf 17114325179) (lf 140754603131070) (lf 8412499016312405999656)) (node (lf 1008911880453062808) (lf 1549304248956272724) (lf 3359031) (lf 8412724220483030745172)) (node (lf 59926672416781) (lf 1099008066820260004) (lf 3309953) (lf 76974940848136))) (node (node (node (lf 9887652997285959254020) (lf 17180917774) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12416622745) (lf 16980549813) (lf 16108011622)) (node (node (lf 6241394717) (lf 11812061232) (lf 6241394717) (lf 6241394717)) (lf 7121298999747529801888) (lf 141304224751809) (lf 7895990184446622285868)) (node (lf 99517413531813) (lf 12839492372788973043740) (lf 3195211) (lf 1080990369707769956)) (node (lf 97318390243469) (lf 1621361843598295080) (lf 16107372568) (lf 8707583853505326350344)))) (node (node (node (node (lf 1335429) (lf 9395355660) (lf 1335429) (lf 1335429)) (lf 1369129474381414440) (lf 1135039063399366828) (lf 98967589650476)) (node (node (lf 10268893331) (lf 1062934181703106586) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 8389615675) (lf 900814493674995736)) (node (node (lf 1302559) (lf 14764851292) (lf 1302559) (lf 1302559)) (lf 16175079625) (lf 3244303) (lf 9298167918430513791028)) (node (lf 57727649128457) (lf 70925010329693) (lf 3342697) (lf 11006828580))) (node (node (node (lf 1006706695) (lf 127552744914956) (lf 1006706695) (lf 1006706695)) (lf 1482805) (lf 16175145137) (lf 123158187999296)) (node (node (lf 828750302635278472) (lf 120957017227296) (lf 828750302635278472) (lf 828750302635278472)) (lf 139100905971885) (lf 139104664527037) (lf 8412471988117571960860)) (node (lf 10625756950164884652056) (lf 135254360342678) (lf 3277089) (lf 1117010368754810966)) (node (lf 12550791341) (lf 1876069) (lf 3424633) (lf 974942))) (node (node (node (lf 756688309476966532) (lf 792723697592205326) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564823) (lf 1859763) (lf 138552693194836)) (node (node (lf 1286173) (lf 11006623780) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 70927023841345) (lf 9150449844055423057960)) (node (lf 1859747) (lf 6241869851) (lf 3391803) (lf 1117024663211278420)) (node (lf 59927477723149) (lf 135255501365474) (lf 1135030259721961539) (lf 720650709317566472))) (node (node (node (lf 11544002701) (lf 90170288537626) (lf 11544002701) (lf 11544002701)) (lf 12416524441) (lf 991351) (lf 17047617662)) (node (node (lf 4093878285) (lf 12617039932) (lf 4093878285) (lf 4093878285)) (lf 9445602264933327044768) (lf 9482761497348356702400) (lf 8486313016404165951532)) (node (lf 125906229436549) (lf 123160135106716) (lf 3342667) (lf 1144046262183510118)) (node (lf 130304007577741) (lf 136904835899561) (lf 136349911810076) (lf 8117306057544056471560))))) (node (node (node (node (node (lf 286725) (lf 9127378952) (lf 286725) (lf 286725)) (lf 8707709976289488437388) (lf 9150666052578913616040) (lf 125354929586206)) (node (node (lf 9961448981879698046982) (lf 846761397039104026) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 94905178124558541550665754) (lf 2023655) (lf 6641530511643681980440)) (node (node (lf 103914654638235) (lf 12617367612) (lf 103914654638235) (lf 103914654638235)) (lf 1468229559387742274) (lf 3227913) (lf 9371954890327439704108)) (node (lf 8412526040113757855876) (lf 69825498701911) (lf 3277149) (lf 74773099339784))) (node (node (node (lf 1089541) (lf 87970325725196) (lf 1089541) (lf 1089541)) (lf 864788446912544936) (lf 1648386740300103782) (lf 16107536428)) (node (node (lf 14429642899) (lf 1062934181837635610) (lf 14429642899) (lf 14429642899)) (lf 106115557187765) (lf 68727732019293) (lf 1008916277895102488)) (node (node (lf 52228882915343) (lf 17180917854) (lf 52228882915343) (lf 52228882915343)) (lf 14430134419) (lf 3195157) (lf 9298185936127558189114)) (node (lf 101716705222821) (lf 8657838173) (lf 3309933) (lf 12617932860))) (node (node (node (lf 10134560903) (lf 1152998479011299340) (lf 10134560903) (lf 10134560903)) (lf 1098979476296319140) (lf 2056437) (lf 15302459492)) (node (node (lf 32437673631771) (lf 990879885126320160) (lf 32437673631771) (lf 32437673631771)) (lf 8523341855) (lf 9445872513899808129212) (lf 6420241643651337650206)) (node (lf 123705863954585) (lf 8120967255) (lf 3326245) (lf 1117018065336205412)) (node (lf 12483674274) (lf 130307497681061) (lf 3391869) (lf 1466478))) (node (node (node (lf 106507) (lf 12616957966) (lf 106507) (lf 106507)) (lf 4362543157) (lf 8389566549) (lf 16107962464)) (node (node (lf 1946378253) (lf 8707854084876131860516) (lf 1946378253) (lf 1946378253)) (lf 141300197744801) (lf 70926889590849) (lf 1117002670025932840)) (node (lf 88255274414894044227608610) (lf 68725987057749) (lf 3162439) (lf 1080990369439334496)) (node (lf 12684992677) (lf 66527500755045) (lf 92369177608216) (lf 84671522357256)))) (node (node (node (node (lf 548871) (lf 129751499767816) (lf 548871) (lf 548871)) (lf 61027123585039) (lf 1639378441399517284) (lf 138549069316126)) (node (node (lf 14161240211) (lf 10335338522) (lf 14161240211) (lf 14161240211)) (lf 12819325083) (lf 113643749955258445950943288) (lf 8264843990133075312664)) (node (node (lf 121508719730843) (lf 15570108486) (lf 121508719730843) (lf 121508719730843)) (lf 15638012041) (lf 3195149) (lf 1080981569990737966)) (node (lf 15503515811) (lf 69825364418591) (lf 3277151) (lf 1466382))) (node (node (node (lf 106501) (lf 96766418878476) (lf 106501) (lf 106501)) (lf 1080969475564863656) (lf 16175177961) (lf 16107552814)) (node (node (lf 1253401) (lf 738678306127511584) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 68727329366109) (lf 8265096191712208519192)) (node (node (lf 87971601793174) (lf 15838593132) (lf 87971601793174) (lf 87971601793174)) (lf 14765695186) (lf 3162395) (lf 1117002671636545600)) (node (lf 128104447385737) (lf 17248821469) (lf 3309935) (lf 1466438))) (node (node (node (lf 1188963496369373188) (lf 1152998479011495948) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1564857) (lf 2023651) (lf 16913072252)) (node (node (lf 85232590957988797898440714) (lf 1044923081460269088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 17114341567) (lf 115457138711704186634616894) (lf 9150539910550412492830)) (node (lf 864779649745649816) (lf 6510256153) (lf 3244337) (lf 8265105231896812109908)) (node (lf 59926672416805) (lf 9003074085041039229092) (lf 3383707) (lf 140754065293406))) (node (node (node (lf 1206980094170578948) (lf 15570108430) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 8120639529) (lf 16712114357) (lf 126459138850916)) (node (node (lf 51131384569883) (lf 11811930160) (lf 51131384569883) (lf 51131384569883)) (lf 141300197728417) (lf 14167680482238421270592) (lf 9298167911833444024360)) (node (lf 99517145063587) (lf 12839492374438441861204) (lf 3293511) (lf 1144046261780856928)) (node (lf 15906349229) (lf 1621361843598311524) (lf 116558433779736) (lf 720650711867850760)))) (node (node (node (node (lf 548899) (lf 1062924286098456584) (lf 548899) (lf 548899)) (lf 1450033) (lf 139104396091621) (lf 126455112319016)) (node (node (lf 10182981059645553131524) (lf 129752707727386) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 35738222026805) (lf 1121531563521933496) (lf 9297870665461944008728)) (node (node (lf 121508719730829) (lf 14764720220) (lf 121508719730829) (lf 121508719730829)) (lf 1843401) (lf 3326221) (lf 8265006135112823734324)) (node (lf 26940786647049) (lf 12913288357932668993566) (lf 3457383) (lf 10738393120))) (node (node (node (lf 11074084997) (lf 9395814412) (lf 11074084997) (lf 11074084997)) (lf 1532083) (lf 16175177905) (lf 125356808634426)) (node (node (lf 2214797321) (lf 8117360113933724549152) (lf 2214797321) (lf 2214797321)) (lf 106115557138605) (lf 141304224653501) (lf 8265105198911463276568)) (node (node (lf 1318945) (lf 1044956066809102428) (lf 1318945) (lf 1318945)) (lf 6376054855) (lf 3326235) (lf 9298185939426093072448)) (node (lf 8560081976655523119240) (lf 6913040483) (lf 3539315) (lf 14764925020))) (node (node (node (lf 110511187370119) (lf 10737680398) (lf 110511187370119) (lf 110511187370119)) (lf 1466535) (lf 2056403) (lf 125358553464916)) (node (node (lf 102265185861787) (lf 8117414159328276348964) (lf 102265185861787) (lf 102265185861787)) (lf 12819226783) (lf 140204511772862) (lf 8412526037910170271784)) (node (lf 11208532131) (lf 1549291054145634328) (lf 3408183) (lf 1080987070099095636)) (node (lf 33538124849165) (lf 1099008067021611172) (lf 954848888547205148) (lf 630578720930889736))) (node (node (node (lf 94568470126724) (lf 120952453644302) (lf 94568470126724) (lf 94568470126724)) (lf 16711622837) (lf 16443547861) (lf 136354877866086)) (node (node (lf 33537319477261) (lf 140749300564016) (lf 33537319477261) (lf 33537319477261)) (lf 9445602264933595545776) (lf 141304224555201) (lf 8264925065921484406828)) (node (lf 125906229469349) (lf 12839492374438441811996) (lf 3244363) (lf 9298276031209849946212)) (node (lf 130304007577765) (lf 128108608659657) (lf 13423050780) (lf 6493992579054663139336)))) (node (node (node (node (lf 1204359) (lf 6936669403027247153164) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 131957302001836) (lf 116559775957036)) (node (node (lf 10671562903) (lf 8707854079378573721626) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 17114833147) (lf 1080958478769815576)) (node (node (lf 18144022454287) (lf 140752253354076) (lf 18144022454287) (lf 18144022454287)) (lf 16107962568) (lf 3260687) (lf 9298185932829023305780)) (node (lf 89464347826477860678582308) (lf 53332690051105) (lf 3178861) (lf 11811577904))) (node (node (node (lf 4764803079) (lf 129751768203276) (lf 4764803079) (lf 4764803079)) (lf 4094074917) (lf 17248952497) (lf 126456722931776)) (node (node (lf 87971199107208) (lf 10738188320) (lf 87971199107208) (lf 87971199107208)) (lf 9298023808193998979228) (lf 139104664395965) (lf 7896017197248293535772)) (node (lf 87046201075363972919820312) (lf 16510541974) (lf 3195173) (lf 1035951073020133472)) (node (lf 102266259734690) (lf 59930430972003) (lf 3449251) (lf 15570108467))) (node (node (node (lf 900803497552822404) (lf 11006148622) (lf 900803497552822404) (lf 900803497552822404)) (lf 2023615) (lf 1728691) (lf 123159664394326)) (node (node (lf 2214830107) (lf 127554355527716) (lf 2214830107) (lf 2214830107)) (lf 35738221944865) (lf 70927023808609) (lf 9371810772940340330536)) (node (lf 1351717) (lf 6376087579) (lf 3522875) (lf 9150593984532266614870)) (node (lf 11879686309) (lf 1108013067185963174) (lf 138554572243011) (lf 9126920200))) (node (node (node (lf 94568470126724) (lf 8117306067439661121562) (lf 94568470126724) (lf 94568470126724)) (lf 16711622825) (lf 1040503) (lf 138555109113976)) (node (node (lf 6241361933) (lf 120958896275516) (lf 6241361933) (lf 6241361933)) (lf 9445602263833815416992) (lf 3318163) (lf 8412580083304722071596)) (node (lf 6641602578041397330052) (lf 1135030266232471708) (lf 3277145) (lf 1144050660901109880)) (node (lf 103915460010125) (lf 136905372803241) (lf 138548935098396) (lf 96766150443016))))) (node (node (node (node (node (lf 548869) (lf 120955406614536) (lf 548869) (lf 548869)) (lf 1433647) (lf 7449976939) (lf 126454441230366)) (node (node (lf 188435) (lf 8117414153830718210074) (lf 188435) (lf 188435)) (lf 12819341499) (lf 2023639) (lf 7084252369413516525592)) (node (node (lf 121506840682651) (lf 140750105870396) (lf 121506840682651) (lf 121506840682651)) (lf 1468220762288046086) (lf 3293449) (lf 8486529189186280128556)) (node (lf 6912548903) (lf 53332690001951) (lf 3342685) (lf 74774777413640))) (node (node (node (lf 872488965) (lf 8117288045344570212364) (lf 872488965) (lf 872488965)) (lf 1080961229026328744) (lf 1648378493627318318) (lf 136350985551916)) (node (node (lf 10671546503) (lf 9445795899922336022554) (lf 10671546503) (lf 10671546503)) (lf 106115557187741) (lf 70926889492573) (lf 131954818351128)) (node (node (lf 88521357615255) (lf 129757942218856) (lf 88521357615255) (lf 88521357615255)) (lf 1744981) (lf 3227925) (lf 963880284305670208)) (node (lf 97318121808009) (lf 6510321697) (lf 3342701) (lf 12617441340))) (node (node (node (lf 11208302727) (lf 8707854071681992327180) (lf 11208302727) (lf 11208302727)) (lf 1098981675319574692) (lf 2007267) (lf 15436677222)) (node (node (lf 85231410240267290920763402) (lf 1044923081460072480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12953575611) (lf 9445872510601273245884) (lf 7895981169550786134046)) (node (lf 106113677893785) (lf 6510272537) (lf 3375401) (lf 131956832010342)) (node (lf 1417261) (lf 130307766132901) (lf 3416479) (lf 17181335680))) (node (node (node (lf 122891) (lf 573454) (lf 122891) (lf 122891)) (lf 3825639465) (lf 16980582645) (lf 136354475212896)) (node (node (lf 4093878299) (lf 103365904662576) (lf 4093878299) (lf 4093878299)) (lf 106115557171361) (lf 70926889394241) (lf 8412670153098246389800)) (node (lf 88255274378863047984037892) (lf 53332555767837) (lf 3211591) (lf 9298194964217533874272)) (node (lf 11611185293) (lf 57731273498665) (lf 94568200896536) (lf 8707556831907562078216)))) (node (node (node (node (lf 155659) (lf 9127706632) (lf 155659) (lf 155659)) (lf 11879702695) (lf 1639370194860933164) (lf 139648580960286)) (node (node (lf 10182836931263069306884) (lf 120956614574106) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 16845856923) (lf 1153058410315284712) (lf 9150287705672744402968)) (node (node (lf 103914654638221) (lf 15838576710) (lf 103914654638221) (lf 103914654638221)) (lf 15570903176) (lf 3244301) (lf 1080987067548958766)) (node (lf 15503581351) (lf 12913288357932669026390) (lf 3293535) (lf 974862))) (node (node (node (lf 2483134469) (lf 8117360102938608271372) (lf 2483134469) (lf 2483134469)) (lf 434227) (lf 132507057856689) (lf 126455917625396)) (node (node (lf 2214797321) (lf 9445471644047699640352) (lf 2214797321) (lf 2214797321)) (lf 103916399599773) (lf 68726792364093) (lf 8412670144302153367576)) (node (node (lf 104464343359642) (lf 140753327095916) (lf 104464343359642) (lf 104464343359642)) (lf 16376307922) (lf 3195163) (lf 8412724209487914467392)) (node (lf 101716705222793) (lf 15101304993) (lf 3342703) (lf 974918))) (node (node (node (lf 1188972292462395396) (lf 1152998479011627020) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1515687) (lf 2023635) (lf 17047289982)) (node (node (lf 102815008792731) (lf 96768029491236) (lf 102815008792731) (lf 102815008792731)) (lf 12819325103) (lf 140754603163894) (lf 8412724190796216795166)) (node (lf 1008894837821505688) (lf 8120868889) (lf 3309873) (lf 8412679184486756958292)) (node (lf 33538393350157) (lf 1062977070778040484) (lf 3441023) (lf 1153049059969204328))) (node (node (node (lf 1206988890263601156) (lf 15838576654) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12953526453) (lf 16980549861) (lf 16107995236)) (node (node (lf 2214830093) (lf 127555160834096) (lf 2214830093) (lf 2214830093)) (lf 141300197695649) (lf 141304359002305) (lf 9298275998224501112872)) (node (lf 125905424130211) (lf 12839366271999406669852) (lf 3342663) (lf 9298276029010826690656)) (node (lf 15906218125) (lf 1621353597059760168) (lf 123155503644696) (lf 8117288043145546956808)))) (node (node (node (node (lf 1106053) (lf 1062924286098653192) (lf 1106053) (lf 1106053)) (lf 1369121227842879528) (lf 139104396091565) (lf 16107503656)) (node (node (lf 10182981059645553180676) (lf 10335666202) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 68723839311931) (lf 1153058410315186360) (lf 6346436649659320827928)) (node (node (lf 990879889489084556) (lf 127558113624156) (lf 990879889489084556) (lf 990879889489084556)) (lf 1974473) (lf 3162383) (lf 131954818580532)) (node (lf 57727649128485) (lf 1843297) (lf 3211625) (lf 11006271524))) (node (node (node (lf 11074117765) (lf 120955675049996) (lf 11074117765) (lf 11074117765)) (lf 1466531) (lf 17248952553) (lf 136351925076026)) (node (node (lf 88520954929289) (lf 103364830920736) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138589) (lf 141304224522429) (lf 9150548914451132366872)) (node (node (lf 35736342749213) (lf 140746079191134) (lf 35736342749213) (lf 35736342749213)) (lf 16510542034) (lf 3178785) (lf 131955624050772)) (node (lf 8560118005452542083208) (lf 15504023779) (lf 3252619) (lf 770099))) (node (node (node (lf 110511187370117) (lf 87965628104718) (lf 110511187370117) (lf 110511187370117)) (lf 1466519) (lf 2056371) (lf 16107864148)) (node (node (lf 102265051635858) (lf 11006427172) (lf 102265051635858) (lf 102265051635858)) (lf 17114325167) (lf 2105473) (lf 7822257249148155150376)) (node (lf 1351843) (lf 1549304248956272664) (lf 3473719) (lf 9150593983432754987092)) (node (lf 59927477723173) (lf 61029942616135) (lf 138551887888451) (lf 8559919828922833928200))) (node (node (node (lf 10470137988) (lf 1044956066809085966) (lf 10470137988) (lf 10470137988)) (lf 12953526425) (lf 16443547829) (lf 16644964472)) (node (node (lf 51129505521677) (lf 990888681219342384) (lf 51129505521677) (lf 51129505521677)) (lf 9445602264933595545760) (lf 9482770506746634698944) (lf 8412499018511429255212)) (node (lf 125905424130181) (lf 139103322218653) (lf 3260747) (lf 9372063007504822370404)) (node (lf 103915728511117) (lf 136905372803303) (lf 116558702215196) (lf 6936714436824497684488)))) (node (node (node (node (lf 1335431) (lf 84671790792716) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 138554573168812) (lf 123156845821996)) (node (node (lf 10268893319) (lf 1062934181703303194) (lf 10268893319) (lf 10268893319)) (lf 35738221912093) (lf 16980598971) (lf 7822230218754297856024)) (node (node (lf 52229017165851) (lf 15570108510) (lf 52229017165851) (lf 52229017165851)) (lf 6107619411) (lf 3293455) (lf 8265006138411358617658)) (node (lf 92919941079177) (lf 8657838175) (lf 3195245) (lf 12013928496))) (node (node (node (lf 1543626759) (lf 9396142092) (lf 1543626759) (lf 1543626759)) (lf 846777897163571364) (lf 1153054011597586608) (lf 136352327729216)) (node (node (lf 101165808427158) (lf 127554087092256) (lf 101165808427158) (lf 101165808427158)) (lf 4228341791) (lf 139104127525053) (lf 8265105201110486532124)) (node (lf 10625756967207516225564) (lf 6510272597) (lf 3227941) (lf 131956429357152)) (node (lf 11678351522) (lf 64328745951333) (lf 3187075) (lf 15570722920))) (node (node (node (lf 900812293645844612) (lf 1153011673150554126) (lf 900812293645844612) (lf 900812293645844612)) (lf 1368215) (lf 2007157) (lf 136353804124246)) (node (node (lf 18143888236557) (lf 129753378816036) (lf 18143888236557) (lf 18143888236557)) (lf 70922862567473) (lf 70927023808577) (lf 1026930677478359080)) (node (lf 55528357437477) (lf 8255135771) (lf 3277117) (lf 9371954913417183887446)) (node (lf 12685025453) (lf 135255501365414) (lf 1135043453861691459) (lf 990866690986328072))) (node (node (node (lf 1215988393071165446) (lf 738675007592628250) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 16711622809) (lf 974951) (lf 139654620758136)) (node (node (lf 6241624093) (lf 12617236540) (lf 6241624093) (lf 6241624093)) (lf 581699) (lf 3416479) (lf 1008916279237279788)) (node (lf 8412526040113757855906) (lf 138553499295900) (lf 3178845) (lf 9127223304)) (node (lf 130304812884133) (lf 132506789159081) (lf 105563719991326) (lf 8117360100739585015816))))))
set_option maxRecDepth 524288 in
private def p15511 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1402053c08901d20322051c0a3014e008a4f3c94500fd2796299851d00fd278e1e083ee93c30e641b749df927e02124eec5190a5e173e04480c88ac30cd42808565060d016e4c4805a899b13342b085ce93b700ec4ac49d98422098a065c35b019502de05b81a093ab25041ad89d50191275e07e8070819b25041ad80cd13ab004c2ab498d86b60224066497b87ae0c224b5c5ad0ad9259e01d807e8d57074c4c745d383a617022e3c03b010117164dc85c1805a01ba2dfc0430b7b0cd418345b7824a158c004807e835f101c1048428834306840d782628b6b010c18345b38076142c4a2808084d7009c13545ab80ca25ea2bbc02d12cd158e034896a891b0d4435543d988fe0f6223dc47b0919133623e84cc86170bfc18540c780d2031a066c0690199032e03480ca860b0bfc182430985fe0c22064c0690191020e0338082810b019c042407f80ce01fa183c2ff060d01b6032806c80e30194038407380ca01ca2aec5630ab915862de85768a8b15842a245358ac214d2295c5610a5514862b085208ae717042b9453d8b8214f22c8c5c70b8915f62c885d28af316ac2be45698b6e15a22abc5bf0aad11062da84408aef16cc22043138aee0c4a2bac575062515ce2b983128ae315e418945578ae20c4a124c557049115562aa82489297019c4a5428589020a1219cc325067114a6241852887bf12141ef49638902258a359c4810d6525962428964831712140c544cf8906133a26ac48309a9134624184d0892b120424a449189021242247c481091d134e24184d28927120424942438466090a3a7c4850e9d0f8624283e087b712141ed43dd890a0f7249cc48712710cde2438336867b121c19e445188a226321fdc1e9098d0ee61fd83b88b1b16ac2c6496780ca0394044896700e5274e0ee84c693a307740c049cf82fa11dc097463f80de143628685c10c7d2736265877c9397122c33b49c9866a0c4c18385730b82159a2d6c5910b59271e24f81c2829f019c2818519009a01fc056811b029d26260228988938b078403d4989808e098a135c989009a09ac0ce40638052018a4e1c111138300cc03b45098ac21422031c0b3009901860d8801780c2005c03149bf895e0dc20c2c03d135905fe0c2801b02fd06ce0d982628a5f170429745b186e205042c0c5b10b0126f62028403076e0f824ddc5031373170428649b7817a17ca4d9c02912a91bc647e84a7120d1bbe25784108c831bbc37684dd0de118fe281804c85a30b2c4d98130852308d416882908c77190431d84dd0c7d26d611a829093670944179433b890e0cea4d8c53b027126be16e8218935b02d402649ab82ae070a2a8c5610aa126a60a8814f04ee0bd232bc1f30cad267e28185258b821492029c0b500a514162db8505133d269e12d82f280a700a4029854d843614142db854c934b02c404845278b6e149a4d1c19b134302cc4cfc02900a514b629685bf0a6d267601a80b90356018a4cbc037132d266e0ab817c87370e6c1b849998032035a196c1e70659265601b81571329157e2d5855e8a2b158428a499783ce01f229dc5ab0a7526560f3817c932711c42604991822201da4c7c02700dd263612a845b07b9262e08981529313009c027498785120352299c5ab0a6525860cb8960930b07940ab8180930725fc037498183e20892177c4af03b60404208893d00e10b9617282ef04c525fe49e84108a9f16442a7497d80ca00b4077806c92f700b4039893d081d16962c885a48673029419c4979846609cc1214977809a145e28b85bf0a0125d6128824d026515ee2bd831292e7013c4b8c5b70a09125e240849692df14642cfc5c10b3d254e2408952850b09fc4a9423184620314142496d84620a124b5c35d024a032217dc25b05f525a62b2859c92cf03242e6c9410a1504ae12f812a8ab315a42db851a8aa717342ac454787fa1b620cec19d0492154c2a3482181fe20822adc483093a133a27fc233057209bc2398242850713fc2ad82828b7716f42dd44c388de130a123c233048d04be119826f048504b6096825b025d1b7609d86db8a1a16c62e085388b2b16c42ca46d9890211b413a849087bf063c1ef46b988ee091216bc48305ae134a120c2330481091611982448d6b126c141c231050514a624e84d0898f055c0df419182aa0642262c5ab0a5108fe119823e87ab131c22284c4879f121c050832106710ee624084690d650bf624086b4831b12140c683b907b9030e1e7844707a902f6061825101790be617e824d05f11ade36e86d909ba1b6a2ccc475079513f627e859886670804196c03700f109f6240827d092d07ce1968449066506e60f980788317062c1ef41b5836a093c0dc46b384fa1252356c6ad0d661adc19f86b88d6b09fc24a46ad8d561ad41a086ac8d570d141a586aa92cb063c1db83dc92c711a42474961805e072c037895f842e14342e0854a92bb14442c2c5ab0b09150e2c8854292b7010c4acc209010101be032806e92af10b420e4955807a013a4a9c46709250206033808092a3078403c494f803e006c4a6c1b100bd15962df85648aa717342a9494b808602024a4c1ad00bd251e28589458b7e145a4a1c0b704c525062df852c927f14bc2e08518927b16942c885129277143c29fc5b70a7d1d3e0c783e08d5f0d2c1a883450d5e1d3c49cc0a10671) (q (ReplayFast.packedGroup 6 0x2a9625f841e88d709dc05f40f590de243c07a88f1125a256c552892085fb11ac17e4aa7921e249c2acc95b008615644bd4aa58a3615a42df4aa38a42164a2b1c1250ac624fc53b4aa18106152410c44ed85be12ac2764a9f81ee01c254cc033153109a610b826904312a3e08a81fc943f00bc50f497392e6276a4c3c10d130d268e287897113452a0e4ed8209125d29fe28d896792e2018a395c0e7023a0b74057872a925f152410b473d83d601ea0fec03703f91cae09c8a3112cd19d605e85e883fb07f403e423f84e608fa327c0b1027510a62148080851b0a340de4623808625ea090c03f024201fa280c46d12f11226280804c8633047444a41618996193a07ac319062e188c406892d087a24bc21d892702c2122448783d7007a2a0c2b3856d0ade26e42d6850901ea081c1ef842b0e56138439e4489862e10f40b0843b0c46203410e8221125a249c48783d7150629fc2b6848909fa0fc454786748853147c2d6842894ff249c4e981bf0186063436f40f5844a071c0f081dd03be20f446f8903004e01cc0cc80f500a2036c53f88c08ceb066446f46238c4610ec496886f040e249c487862f808625ec2b785210101188e21d8927125a188c21e892f10de291441e890f0916010c4bd85670ada26e427e862e8c7b00d44e8462f93a6237c017815f00dd188e1eb890e8a8f0c6c3334223876e0f6a0b0c223043e064c21d843d124e24bc496890f03160f5c31e8623153e20340d388df018619b40b0862f0a8e19d427486630636191a54fc955004a009c03c883c93d300cc03c4955807a25544f4897a93170ba44c54a9d82162702093c08b024e034a54dc271047d2a660878074952f07942634a9592ba01c2549c1a704592a460ff8a84951f122436c83f107da064c1dd817e951b12bc203897e87b309cc06043b5830e0ed41ec41c185120702545c1e91355080e101807a949716fc0218a4b0add2a2607c839d06b226fa543c03303d601e207ac0f500e52a160ab828903852a0e01e83089503074c0374a7985c229e24f9c3c70835161e1b889f30b0d29fe056815294fb042c1bd4a7b81d60d4253cc3ab028125de01d80628d0b08f4342463f807618fa3a0c5fb069617e239dc0b10bd91ce609289668e5b03ec394c1d500e51c9e088807a8deb0b6426946f390ba21bc1e0886c8d8b1b1437983870de918fe013863e8d53039c44046a5813a04ca04fc7290e5a0d14393409b813e026c01146a3807625dc04045b7878220ea1a8c941128a16da052c0a500450d2623c8244868f0d441a386a5068a1aa21a3c349068e1d021a8c7390d460d4439d417982f2030a53bc043010928661ee86de8ebb154c2e1475781d601c23a8c3c10f311d3650c86ad927e158a246c6ad069e0d0e246834706861d5a246c751069a1d721a7c34f091a0d243a64a7583a61042539c0fd0e9225741b74a718066290a1c9c4cb072529be08a8a6d83ee01ea4bfc97f00e5029e1ad80a693c30ca44f04a6b8a26147c037800100fd24f606b802103851d2601680fd00d91d1614480d6831f063c1ee474389f213dc23386b28dcb00bc1e0893c8dc30b1c4da424188e6127c4da824d059e0fec12042918886113c19740cf819e0a4236fc7430dca1b841f286de8e871d141f583e90e851d163a483e70e890e6e1ac839a94d300bc0ec806e94af0bfc52b4a6787ae0fbc27e856c94cb155c2ce8410837300dc0dc4a63820e0dea530c0f700d9297e0888a2293cf128c1bf450193ce140252ec31306db16141b64a4193c20d645204a5b85e208b252cc5450b4d295e4bd84070ae926ee01389ba927b103c49e806e94ab0d6c2b94137826e0862529c217010615264a2854894a325145264a4f893e26d22b8c5a50ae12936021807e8aeb15a42ba4a4b8a4228aa51fc0b5147d29261048082948f042c03b4a458066254251bc089146d290e0fd80789467048c1ce8a329483161418949ad805200ec4d68501128a28ba183c33f060d28fe01d8a34947b15a429840a981520cf251dc407081d06ce0d181b28ac314ac2c34185830a00f42b04a3982e2008a220c55d088128de08f835d019126ee07789bb135914b61ad811d019214b409d49a58652269251ac123074228ce515813b146314ec28e4a2f823a01fa516c089012128ae091807e945301fc4a3806c93a3055c4e84a27837e070c0c482cf04252896100803700f9288e0fd807a944313142884a1f839601ba502c46d140915de0928576943b11b41214a1b866a0c12107c20f037d28660928082942f0cd44f08a0b060928561d8837e860b0f5c18249cd89162732507c3fb02ae070c1678213049e06245074a1388ee091a508c08901ca158a0adc15b07a1283e0be81810792090a506c4330966107a505c5690b0528262a78216940f078c20e451793b6145c0254a0584ea124a501c021030128060f181be93ff00ec286c02701fa02cc286806c937726ec03649fd824a01fa4fdc03313f307bc03c49f792be01ca4fac5670b2b26e403944fb89661062250c50b00e5127627d84f9093a1352169c2d309421352124c5950491250e4a1841e92e725cc28d45338a660c4a4a1c42f13e902e605c894293c30d644f049f587a210824f9c51500d927c621783c7083927be10383fa93db0b3c4da49eb872216342b5415f87e2057c1f649e98aca) (ReplayFast.packedGroup 6 0x136285894513b6013239ec1150e7916d6087873c80f301e400d89ec892f009c03943f7866a27ac2da43dd87ee123c24b8447049e0f721fcc3f912c520ce221832a903b20cc074881c94a3138433549af84be093c0604271806a06041388ae51312022a399c10b13890d3604a834d011d080e08782028473041c11c41c5846e08d40e2825304aa084a391c1c70e3f08dc11a81c28e3709541298237046a084c0de45498a9226ba0b4c03102d11c56528850a8e2308dc11a81e303850a9e0ee8299834e0a9a14bc23504660a6414b8723052a1c6a14bc23504660a5c14e8710853308d411987150e3e0a643994b238a6e04ea57dc0f915f52ba60ed8ae8964303cc41b418d8316088c0c6818095e309cc578495580562552586cb0d124925560cc89548aeb0bfc1ac857514ad01f60fb807c95f712bc1ba4af783e60ca42f64add89fa0fc2207ca59081d0e461c88a368e5303f44eb859b92ba27822a2c3ef0a8a166a2c9c02f0e51105e20b837e87230e4429ac5350b252b564ea857e93eb27d450d46d187821b4222ac455098112de1e084b6939f00c4078823d011d0286050833c82d308f40b4493b805a00c4414458b81f608f449d80728a5f0cd408f839106ba03842c4858b0a5e15a459080c8854f00d457b4119854e04640694993847e005a368c7070da20fa4384488781ca221a3a3c74706f61154222832e8fc70bc41d881528e9f132c33540c78112031a2d5c4bf15f512de0ec84070b550abe25b8afa854f036406982a7055e08b23a5c10d15b91d1e1bd899306fd1b8e3a5874707d21b8a2ccc0fb01ca1f8a217c59908b20cba20ec1a7006a055c4e7863c88070c6c116428d84220a3215ec11305d207e425f82bd15aa05d456443c384be093c05f41a1885e089c20e841f078606843a78402964300242de4b1f82260a2449e49c7938e27b2142c28504f2054a58ec1e3083d2c6e0d8842f03f22b2258cc3af162f0c3c18e4acd886a281a3afc4ab073512ee19a839f09961d7a1f0c31d090a0eb41f089bc889f0a2420f84bb15990cae227832a883b10bc20e439386ba04941c94b15897e1082589c123149911a613f80be83072814249846903051216242848108050bae175822c95ef08cc11b817c8e8b04343a2474384662bda359c5650a151386264863b09be1384333449d893a1d0c359844509a92c46178843d04512ba62548ae893030ba44c04b0f8ec61dd42748734961b129c574497988ee25e2585c58506e514ce032835d0a662842156c2ad038518f60d3863c96130ebc1bf440d880e1032244c03b09112c1e2538678960b101c254898296070eec4c243b7840e089204cc2e9076d01fe240848309f1013601d850b0a1e25144b8807f01020264026409d82a602740a84b01887a2bfe1d9831c951b0c3418e43b783e208b2160c101151909ae2028403076e0f4a04cc0990582082c1354afd85e210e40ee822c95f704341bf44a181ca2b4c25040df81be04ea55ec39d157913de17684f695f303f4253897e86130024184495f92be2a0257bc26f04c5252601a894895eb02cc074809095e7101c213441383a212bc20941b3836602e400b40ed895e03b41b844ef89de14a2578c47b048611cc1be4555880e2ada0a0c4af02810a0e141855495df101c2ab4ad981622b62532c1d1095e2992576c2cd09a52bae0e884af15d3101c208408b8116008a573c24d017d2b960d5819f04c52b8e04e8262935f07444d745cf83a21bba2c0c0dd0b9d0dbe1ad836e828305042c0837494cb101c5324ae18022025256fc10b132d0dbe071836e95bb027404580d295af055c56b4adb82160e0256cc0f102812b5e14481e503790e4608f835d0721086e56b821a933307ac03ec2890212266403e4ad78b3e152a569c06915a528e60bd8a38940700645014ad583f212fc20d4ad386ba155a11cc239046a035a4f6c1c313da06fa568c0e500d92b3e222845307a12b360e18a8b02b5031e07280c68ef70f5c265877a9597027405f4a8d83b62a32296c0e30a59033603480cc93ab01a44ea457786ba15da372c1d90dc90bbe03282ee929b0c344a6475783b61d5a1a7c0ad069d10060f48400929f0c344a743b587ce0ed2542c1e5150909061568240931b03a44c6434984e60d2219cc48706712b26174822c958f090c0bf4ac5820e0dfa094c129130d2b0e1648212958306b400b4ab388ee0f2a557c03515650aa61868061087606c4557831c834313c414240b78342017405b805e8343011c02280b90342005a0a6c2a905660532143c1df050e08440de4abf801214e42928090880300d40d68157078e06021f0c493088e11a41f084008e9b08243a6414f8076053a55ec35906e127c60fa89f0946f037451b4a2d81ba28b255dc97b157315bc284806294ff0bfc55b4a57807a16f24b3c9670a1d26ee01d89ba862700ec53f895886170cd402182ff080e019c1ac83990af60c4c2b985210b1a159c1c7830b0846020219bc0670086295a190c321066d2ade1ac8556956b072c03945638412158a258c49b096113ce07280e9108d11ee23c897888c7118c1f5826d84da11ea1fec3fd04f909e6279827912a52ace0d381809563119c2474aaf829608b249dc93b02d1091625b837e82eb09c423b8175048909d6236827509292ab6103822a955710cc554c4b5083d))) (q (q (ReplayFast.packedGroup 6 0x7dc18d84c10d6e190426d84e509ce1dc20b6c7510f7d055626e83da81a3159431140c58896092c2494059841224ba02bc7510cda1884338821f07d2186430a83e50c25015639a871d052a1c92011c72f09ca1d8200ec3d90de2015c00e82b7054a0ae4139861102860b8c17686b902ea05ec011805900aa031202cc37d08ee0cbc1918a38804707cc00e805700b21bc430882ed04e61ae40b8817b02ea0b8c0a182b7054a0ae401180c58466017c59380471312034424180c4804701540b686590ca6008c1a281550ca105b60b6866700460d040aa865c82db0cfc1a5865f004605561928938829719cc33b40d581aa2c8441240bb903e03a441b405787b2007415a8057069211e412e8273046602ec05f82e3065602e205dc035033d015e13980bf003a0adc15c814b0176007402b825d056a0adc03d883681ab03f407788ba80eb00b40b640578de2016400e82b504da007415b82b90176016402b825d0486007415b82b90c8617d432680750286035420582710ce1035612e824301de232a03ac2b7054a0a4c0aa840b01aa01ac03a41558ce218d430284e308c2126c118875d05c901d6279889c80b311b400e827300b1015e00e827300ae11b402cc29b0925015e02b801d056a09b418d862480af0f640aa86f104b20974121801d056a0adc02c805700ea0bd447c882f03b2261446842f584e6007417480be84e30d2c32a4259803a0adc15c80ba82ab09cc060801d0c220b8c0a1814b05ea0ad415b82a50572016402b827114060554068848304b109c600e82b50c222a640a5825d04860adc15c826d0176239413842f5803a09cc14dc2ed017d09c642381cd105509b630f86270696187212ec6f1003a0adc15c837e833f067c0aa42598e8603162408487070a1e443e680c504b102ee05d8366818b097413680c50bf2138c2fe426d8c72138c319425d8c06138c30642598bf618dc062860a8487007415c82b5084105ce1d28399109905b607e87491442025a00ec01d04ba05cc0c4816d047d05ce27f8273143a09b40b9801d0c6e09cc370825d04b20bcc0a5801d069618ca0b9c26d04e61b8412e825905e6052c0b982f509ae050c138836b08ca0a6c24d82e50b92170c2dd8553048611dc118836906961b0c23186ce86d31b84139825d04b20bcc0a1860a84630afc118427184e61b8412e825905e6052c334838704db11ec32d82730dc2097412c82f3029611ec329817304e61b8412e825905ea135c1798143003a11ec1b4826d0d9a1c8415f80c50536126c4b6855d0b96090c22f82e484db05cc1b482730dc2097412c82f509ae0bcc0a18261003a11ec230827104da0fac121844908ee1aba136c4d706d2118413685b90b2218c4172c29b096109c636086d7057e031414d849b0d9212c20b9c5010dc20974139825905e6051c0a5847b0bf205cc2fb425d84e21b8423d825d05f2052c0a385f7140a1d020b9c34b0bf505b60b6817303790976119844304ba0b94308438987c62862138c2730cd6036c22182cb003a035406d8af1047e0cb426c40bb81b602ec1384387869619f21c2c38d070e183c1c28600870f0e1c1c48660888709cc22187428de309cc33546e184e60304139824308ee18f411f466b829602fa0aac1550301110e221824289b3136433580fd110d19ae26c881c871b19ac32e838d0c0510161e38404895712ac3788902895712ac25489188907120c166874289bb137427187788ce70fa4339461184e602fa26cc0fb01ce2082223c64b07d618421edc7770eea13643b0401d803a08fa05dc36b06d2194a00ec273058e0074179815703ba02ea1b3c2710bf20d942fb42718bfa196c1b38668832303f407d88fc803b050c16382730486110c3a1844504e206ec0a5814703ba26a40b986e1088e0f6c0c8801d01a50f6e06089ab07b509c616382730486111422186e108ee055c1198271018102ee1398243017611dc5574af580520ca457a474f873e1d3a1a8c11d06a22c8a1fbc9410a6e193a1cec123073a0d641fb4b39894e0e6a585ca1511fd2afe0918a35157e193a247c1230911119e247896308ce1062505c12314910d4e19a839f06a505ae0c4821282cb00ac025400582d600140b24853913e048c42947038e0622fa382cb0b0b451c0e46083c11151061601381848e03282c4f040d98246193a010c02101b11b2e19180d68d931d744b646c78d8e1c04364838d0e091b1e38186c7070a1b2a381c38707121c0a56ecadd0ad92b4e0ca819b11b92b460168ad0869f0bfc5694343869e0d0a59bc10300ed2cd627e85069457019c4a28557001a28aa577c2ff15dd269600480f313492cce4e384208ae3101c2b88a3a966307340b34b2f83ce27a257fc2e1120d29d62038a7492c308244b049b18086143228ec9b10a3926ae186843715fd07960f289aa965b034c2bb888e8b2704042c94b2b8c4625ae4b58af387ae2bca594c32911d516de2db8828964f006400e805e8d4b0b54352401f803e006c02f48e58396074c4724347867a0d1a519ca3301e92c96194883695cb0b3c0e14ab9906a010c40d4a3383b2074c467493f81ea20b40e68828925f24bc040464f8742193a37ac0f31465029e09280a7127e29322cdc74901fa166a1d1c3a30996180c37a866a942b00f455c8a5692ef25c44bb49ed896628524f5c1031381) (ReplayFast.packedGroup 6 0x8f414d8331012e143a1c0c3210701058e0b18094885f07bc1e6810300f5108e211833d0d79108e123847909720e0217bc12305ed10762d580e4814b029419e421f8112087a151c7010b7d032e09280ca847708ec151441b83b6170220ac1db03a6239a0a9c335101102ae0a88153015608a2207c1a7130109c625f827081db0d6c076422583ba08920e0c1ed0381102e044816687eb04043af43eb8012273a118c10304610fa619485f687cb00a424743119412141a03cca43003607ec188807887b71fe41e0880c87b310e452d4231803608c20b3c04302cd0f4e0f7836716650f360f7836704610f2e255891c878b07b458a410d821a0b2a0b4c2470d79004600881688763256c104854887470b7456c439b85ba2bfa034c06914a90bae0f882ea844b0cec112438d83fe27ca1c4ca9b13250c464e3844508a6250a0b3c6ad13f9005600a8311081e059a095c2d50256084a065c9e501950e1e0cb89e28007160c2938002870704044df40978a4e2b82049c1230745000e04b800301250df617f835913910db6072807282b706fc263815a86d7292c46d425184a2269a1b1c3630ae50da61678a8a869320c42578836866300c41a44245822609120fcc1f9155509de0168330828709dc0a142cd859a13ba1b3c01b13f10136013804c86af07b42274353805a12821a4c1d50b150d060168af8867f12144de433b83ba1072198c1db16090bde0928878858f09bc16382a505ed0aee519893e8177095c05d42ad85760ab216cc2d90a510cae01386a282c700440b14325833606da17dc10f00ed0bd65088a3d0b7d0bb612882fa85cb112422a4021851207b401081c285970a240f6893c85730f1c41d42b7874214ba0c7c1f5086a107a0bbc3c7057210540bb82b70596063c27882ec831f0adc0bb83c7082a063c23386e2856f0b2c15b8035006e00941e384a310160b9449a8a1512650b961cb883b123e0d6407e85868597105418e42b7882a05dc16582b705ca0bb6371818f878a0f1c0c783fa85cb0f1c01a891f1016285448642cb878e0ae601a830e856f12cc1e3841508cd0ad60e98059041200044af40ab84f602aa139c475085d06ae0d58035002e007c139817c8117011404542a787ea088a14dc02f0e590626044856281570624055427183fe106a12ec7690ed61394398424587620912072c0fd04ba0394447425d81ca09c412e87e4852f25142038557001a2562135c151013a25d4060425d81de039443c83af01b609ac4d5825d161109ae072826b10a10a164b58a1a84d7036c07280ef10f209ac14283af01f6101c441888d112622442df855907ae0cdc19a856d0ad622042d6857913160dec21280ad064e0e0c1aa428581ca225a135c0ef01ca21e407d80db04d60a5c44a83af161212fc25982851112221444589070916156447384350ed20e7c47f429784e203bc072887901b60a5c2cc87e7053312fc5844297875e0c344d5831d085a2c2445388a5113e156c3a74295861a10b418e429389160d4a145c1ed154909762ad825c84e303944468a15112109b6245839f06ad09ae072885084bb224444b874f11310966540894712b1095e07280fd111d04c6128824d026109560ca802b036d094e165813084970d6452e4243880e1b9211cc1d3147616742d389450a2a25640008a80846f078c506423591ce0734119c195150508c64e3841e84431ce4092835d13b9087e4d0899f15e908760e9821d1181079614581e4843b071c10e81cf039622a426383c7116e2a1445e8879117e22e442a812d1186259409283d70c0d08760e38421043e072c0e381cf043a22dc45584b5115e128c01680fd00da14442c2839b1159087e0e381cf043a22dc548887915160a0445d898d0b9a2b4210ecb15116d07160cd8a82837b07bc0df41b7807625ca0d9c36d0b45068e0ec898e8343078c0d0414382862b2a055c2d515c5029605580a4803b026c00e419f8566293a0b8c55b083d02e600c80d280bb017402380450365017602e805f034602e20b6c45704a6117412b816d075e08e419d84d502660e143dc416d8f66015c3c0844b0496117412b833101820ca405985ec82ab08f434f40c5880e15ea02bc79f054e1e7c02b87110f85015e3e2802308b6112c20483d300ae05b43df84510ee60f5c3d6405788961e7c011824b04ae0c340d8826b063a005c06283b3017d01560448af480471c8c3e281c508b6115c22582530496015c21d8435087a1144268849100460a641e680f50f8e05b4383870b0e12108c26f86f7043a1bf2011c1c5086a1f0c0e2844b087a10d422b802303be1302011c1c5087605c421a844b08b60f340b6843d0f8e087c110824b0922094c22b84d104aa0154011831b0712077c3d44023961e05540114055838a10d421d844b08b605c41e6821f04421144125843d0922094c22b84d100aa1d4436f831b052e05543e34055846a08cc3e784a902da01520bdc20702eb16cc4c7417183ba071202bc1c5086a03d40b887c5080e015c0e2843d046e08d43c087890f1a1f1c013898f0076142c4c18945095202043d2820703e206f202bc1c5086a03d40e2843b04961144225843d092210d422d83cd00ae1efa0b8c1c50876071422d845708960954129824b08a21e043df8435087a06e41e587c309a212443e381b70f321b4436f81990442)) (q (ReplayFast.packedGroup 6 0x23b4474823d066a1c62076c8ed11021aa420588e881cf0ebc0888a6f0e661d1c08882f104d61f8a04fc051003e1f4c41a8a15107101761d78b0905b20b340a8402385d2044c4c58151013a03040ef8974803f0c341d7831d085a10ec01189ab1386039c0d6803512922b044ce801f014a011c0228183013e044c1bd829100ba03b409481510d4a2a5a04fc747028e027c42082171059039e1d7831d01ce044c584855b1082058441c40e7840a210441c82bb073e1bfa028c0e700a2209c464885902f21fbc462855912aa22d40dc88aa82f323244628559148a22d2028c0e702f220dc48b80510316204c43a81b711ed062e0c5855905d61f7a0c5c2eb0ffd01461878b0100a105e6073891702f2039c522890901ce062c2ac88688317039c4754179906e039e07381790316231c3f88a151199062e0bc8825038a062c0dc88a9117225543f541c590ae0bac3ed418b83161fb40db88b28317156417587e882f322fc4128a45116222e42ac885481cf062c08889971386039c46e817910da06f612a880a82f30b7c47740e785be0d2c0888997138606d439381c71322006c07381c503360c1c0598207037a05e2073c7dd0ff208240cb81ef01cd0d2e16f8991004a04444cb89c3075e105c18780c306960c7216fca5f07e5085e16f8830831720ec0c5881b106a1564416418b842e062c41d42eb807a2aea11fc7d31052210407a893b007602cc269418b875e0c3c580831d0c86062c32383d710860e7c422418b8446062c1ee8446842f206c10b883a844b0e7c3214217842e00d40d38215075e08940fa84cf015620e40c683d710820e7c3314225842e069c41a883d09622cac4208207087a0bac1124217907608541d78217086a133c263831c842f030c10a8835107a16dc258866f095a210202cc2090062016410b800b0942152a118c17f139905e601b81790de61a6439e8309047e1b52073c037036a00640bc83db0da61aec0dd873d01ae200407387e480a306e446c8869100e247401880b30076122c02889191446290c21a820303f608c21a5c1b510c223bc3fe88cf01ea00ec05983c1033201443758699068a0d2c37483cf0dcd134e245805084c720f4131881a882f270c3938111075e0c3c20b831c899f20d44748a5f1171131e41c8435046e2b340f18841054e05c43bd43f393860c3c1f944c3881e08921f9c111075e29bc580874680a306641e08051166a0fca258ca4507db206c41d862307ae122c2b684fd07da0eec31e85b6895b10f445889c3105910ce155816b02f902ae2198a5a80ff0bc452d807f015512ae2cd88da8953166c49044a591fa2ce448344a18a7a0ed2008c0b1002111fe11e835b0112115a1bfc10b06fd10e6488804310e10c2642e823d10c9037e1038224812b0ca404a4097823a037a001c329047a02c400140958536143c293850b0aca144c2a180fb047a07540178097087202541f3830888fb10cc27d4225834e08921a6c08901ce0d32215c11d14a510863c387e10f0a0b9a0a4c94502910ffe1ff8696878b07a41e2842109722b1a0dbc19b005206da05cc10b0172291a114c47d08fe10aa09fc083027e081c16d82288727259c14d40c98112049406485350725126e0ed88fe89272744559899a8923068c4bb850e891f047443f41df83be2c7a19cc33901a504060ed8100890f0dbc2b08a2c800703cc0018afa88831ad425684a508810b5608d80d284430d6451541c181d208820acc8d704862432010c1ed03820a240e1815904260b54010448592de2baa230c21900e1109e0e781d3120506ce25781b30b9d0b9e17185d280df074c171806e830f074411e81970782061a171c51308c2142a131c209165503b617382e304c501a625782ff06b601a42ab85670afe03b2150c95b084e146210cc209039e146428f859f0a9e29d4150821887d70bfc1f54483805e2ad2232c46511d9120643889230aee225a23dc08901ce1d3223ac56f0a4229da236c71500e10e4619a839088d7076439444658b3623aa119c8d710ce08cc488446381f623ea230c54f0b5a251401f445f90ce23ec446845d94f6142c3ab445b8162178a22ac519000e15ca1f5c45512b505261f58148884f073c2e24413816602c43f943eb835e0e2c52443b5832e0f04598438394ae15bc28489b286230e8c01685950a710c1e0cd8311134104060808a9507050b165338a1a856b0ca43aa426981e21a1204bc0fb012d09264c380e4830f104c52c8004802300444e7403f83a6101c1048239056a25640d7895b149209a42138187076a00fc162824882cb0fac0b240ed81da0c1c1b94457812a15841b944558a42031212ec2b50472064c581424d89960e7c26b876d15da156c126825c88a7039442480e91045114633d82d70c59111624f84c287eb0a6c4ae83f4810b04941c98aa301090b2e08282ca885f1ce4551839286d307a420f4297809a263a0b5c36902d5093626984cf049a1114248417f92c605fa0d5c203085d05260338296818b019c06241338292005a051c0a30265017e01a805f0356262217bc2f710d622f408e889085ef0bdc42a811f10a109f62cd891e82ff1b6413e817e889f18ec2708a5109d219fa128c25108d5111e2238644889703ec2ca4449816618fa221c00914510bce12782f2887308f407d8162866307540e588e6812f) (ReplayFast.packedGroup 6 0xebc4d5831d085a054c0ef803e840b23b425d88e8807f00b4198820507121d1c06d810703320824039861b0a26142c117823d0a9e16b44a28903045200fa0a9c30d075e0c74216802d02a5077e0898b0906f612f419783230e8a03942fa41538f361e5c467806f11bd043600f80ed83620c3421d8017063a054c1d783c281d7078c566822314261bea054c3af086a2c5a04ec3af02260ba44c58151013a030408d827b076e29da00fc361003202a4086801f117e22c4068c5591171007e01783af003e23bc0e580d1121a256c3e0851900b226e42d5836c81a3072c017890d12b62404225851880b31ef40378926803f0ebc075811301a208242ac819703960164529890f023612fc4f681ed0702007c48540d181d6044c068829911e103460ec83c11476167406888e881d700bc19880eb041215640cb846313ed03ae47380eb11d2239c07d823d01da23b40838127066a108a075c0eb11e1043613588dc815308cc0548269021a077c38188bf06c2006446081d9147616742b28623117109a6054823306c20064134828f117e22dc0ea80fb005e22f44fa88b8851f041c1d784351612298c25c828f065d09a61b0801902ce22fc45b80eb1181059e08383af1612298c238832f0d960b9416982f1087a1f8c17e84f881d703ec25b40a9846602a408883610032059c493889303b209a2054c23306c200641488879116e03ac0544291875e0a4411b82b1121a224c17a891e856310d415888ff08ce241c245839f0ed10ac6072802f03aa0ac444889f511190ac611e81d5005e0b244858a110a622b340f1852705610b2611e81d5005e188c2b38525159a078c158c34d14261be2148c167124e24040eb889304d315dc48f416781ca12dc44a890f0112059c490423386c20064454826903be237408383af1612298c119847111be0cbc21a828f88b20f44503426990f6235c17a88da8467234c46b80e188361acc311407980a2051c03b80790e6604d405e80e104d202d415d823284d31ccc09a80bd01c2266409a80bd02160a441348800846726640858291051d0386070812b8626233a070c0b102161fd410489990fea04d43fb82dd01e21a1c3418ac305920bca03cc077026a02f403c80e104660b3409a80bd0ffa082408a80b10fca04d408e80dd0d0204ac341423384661fe2070c135017a01e415880e1059b02d411f82bb805600ec0ca851681c3200405887fd01c21f92158c0b1119e234c070887a80f329bc03c42af87420e4203cc135025a078403c807b01b60abc15880b5147e178c2f388ff023a075c42942b1826a02c4400812d101a0bdc0eb8690855f02c43fc8a3f091e178a148c24708e611e456d428f91ce09a6058826880ef004409a830d138227a454e8077022a071c0cc827f841204d409682f71542182421b839a833303b44734011865a0042070c2dd023a03840cc423f935a22020dec8f1165623a20ccc51d1491027e1d0835080230664008886d013e06d442e8861032e04d405e80b10bc9027e4368033138227a408a81c710ba2184433809f13f21bca04fc3d7032e0fbc2cb853d06120012008c1990022027c46e81bd11dd027e11f827f0ab2027c402427f8ffa2554474423f919e1fe404fc0b515a6027c4ed4011806627e40cc89c113d22a7408a81c7002223bc493890d07622402008c26b0022082402c81970ab208fa008c26b11ce00442b3862311d10046478853d0a4a0f04008426b919e156446b423f8856226a118c123141628c4327419983321ccc21a8a6f07990666118886d148a217406186f314de04d405e87dd016a066434c8a9b06121a82118ca450e6629bc09a80bd0462030c0f08951004a08fc1358819135a228a135c80b016a179c0eb8900847f08fc40680b50632122211fc3c10c42075c40080b50be108ce4d6887a846307844a8807b004a042c3fc80b50912047443d422782e208c210bc7d50fae05c40bf89cd0fb1071613a83b9133506ee1d682ae8303055c4cd8ab3030106de0d38035061a10ec4a68ac1008e054a0c5c21500ae069c01a81dd02ae124c4cd822d044e1134137801d0592016a0c4c43d047d01660cb81cd00b1051e0a3881a82c30fb44204153867e09fc1f04147906a01445258838822310d4145401183ae004204fc5050a35014600c88bb00a2006404f811110d20cb40a3815302c105e612a880682c3201c12a88ea82a727ac4d589151212010c475888f02a624720a3c8d1028e0c4c3fd4147938227ac087814682a708241cf8084828f234447188d508f621f2088c0510032027c0738111100d04a608189c48223242450a891481cf10ec4e0830d036204cc18e409f906e00660288019104a027c42a80d713822a7406d8879117222c40c488bc815302a445c40d791620c4c3f5409f904a035c04f8077887600cc0d880771299035e186809e8153102c45e409f917222f450a87ea80ef005c022c047008a11a419f401f8d8a0b5c363401980a2007c04f872703de1c9c0e38111132e039c00c87dd10c221740ca886b070608ca00cc129062604a410481110e4e01dc00c83af028e02e406b837f14fa02a40dd849f056211c4260843704121c340a98804828f201440487e50b7e049423a412981ce04444cb88cf0e4e01dc00c83af03d6239c07680b901ae0dfc53e828f015211c412384c1086e)))) (q (q (q (ReplayFast.packedGroup 6 0x62a023c1a7006a26ac1868046801b00e402e8407026a001c1b08067012a103c10381f3065203f4050800d13c2037c2bf81050baa2ada050c90b1656247a04ac03900ba02441ac80d311f60cdc480409191fe242c48f862312d2025202ec40700ce20e441a8ab906f9011e4a6894f087626740238183067d00e60488039123203d447883af151a2a9a01cc091026a01440038035007203840d689ab061a2b04050805d160608e202ec8eb11ea0ebc089805d0409038609a8007006a01440488039016e043447780eb037a0d741038ad7110102de12e88ec807304d40038051082a02dc07089ab061a252401c816f0f461e9c17388e682df101c0b78209018a0fac4a5842904320e2c236416f84ee23d20b4c88304ee2262070c10d11ce23bc07088e881d723bc19b88e8816f10543dd88ed0f6e23fc10482e3121611844a54091826a014400381a70122248448c80f5121e06dc04c816705ea2252048c135000e01442038091016e103c0f882070552003454280df911a2cac44940b7826a001c05b88fd11f606dc48080eb066d02de09a8007016e04d4028809108ba037a075c091026a001c1ae80df016f08540b681a7006a18f40ee8157133611dc1548181014a0a3413a8273089a03ac05b40df826a001c447888d036e224c06f8b2a812304d40038915121606dc048891e824b0e641ac832901fe00c411e824b0026115a006c1250a66284400689de80ab0ca402a856106e9052657584af0e09016601383250f8201620a2c02d0045012e013803b0f3a1e841b08b2901fa012a099c1db052d04be0338407025e2404486889300d3010c034412f84122cac46b818711f5024e26b8092819b1c44066412782ae0ba40f2828709a2113a086c409018a15643e0802d00b103163d787ab05cd018603080c48183009c192409b834a05bc04d80c081d707744cd8979025e100c24640d386b20e640804095880e076c37740919656081c261407f876610f403f4085865202cc030c4af01fe0dcc2bf85830aae149c00980908033006400380151176166c45e4015904a001e00c8061000e005404280950956287c285894512b6166c485409591b200bc10487b10f6a01bc48c842d01d624544d5891d09961142042c0071052034c0a389ab02e620e442084cb028e0d64104883515720cd4042838f103e163c2d6857d035e13b441e82cb1061005600c806108ca20b2003c015000e0254086896104f904362558095922e258446c4007828e20a441d883906b20e64003883d1076082441a809507ae0ecc218876507be1c3a00ac82d11de233c47588ed021a23a41cc8335002a188a086c8ed119e11ac47840eb82f22362069c2550fa5025641d88351082065c31183d7024d021e4ff87fc802b0d642b3856b137216342c9838f11ce132426588f5076610c425a84f6800f065c03381cd078215c4003801480c30064043809501d601840a480d280c30184069c59b101226c4485406188760c3415489ab03620184593802d063a071c099814501a6095c03985130b4a1ca4586892081d7025448a88d901d6242419a810d142a201a086c8d908760c3458d81b100c206441c4831d11fa04cc050823d0d7903ae48c81d901d6201c0d1850b0aca295c48440eb88760c340d88061164e0c740998145165903261878b00812b07cc07581690956025421a810d123e24ac07e835907320fd4064890111260d5c566410d8652043421a891309162b344b1875a821b0ca407e862307ae285c2b3856d124a26e427e810c812b07e40c88095123e0a8c4864095865202543948a1703aa23ea04ac90b012a23fa0b4c0eb03e605a40c4806711c2236c46f83a5094e09dc1ac840701fa0ca452e88d301921754082887a82d30ecc21e816903130624493846b123d062607e8329096e248450b890e82d3236c1cc82b481d706240758435122e24540b4891c81d707e446c8917121223f41eb80ea8313236448c8243122d05a624584cb159a078c4b181710ef9058633b8ab10cf103ae0ea823d01d5057e059832a824f122c56e4087810e10d400c8147164a07cc093414983c60aa2093c83907321d5418a8736810f00640a38087024e20f4203806702571f4c41a8575107101d617f8074824f2c940f9883b08760c3439b40879052021c59281f3107a0f8c06183c103121d62043cb2503e620d41f1814705fe188c2b3883d010e0ecc0b040878b3e0f8c0618067107a16dc203840d06c61d4a03ac4a70495012e059806d00ea142c287894512e2149c2e3804b0122082c1068267010e0672066c1e3037e083c4ec40c5880e0ca402a835b0a46149c29580c5019a27542c1830306020afc2208372821b275c245815e80471ff43bf878300de203200cc023003202cc09582bb11da007e50a88e880330d8400c8023003e1fac01687f9075e1ff4086880d100a072c4ad851913720a6c039841d1001043654085130a1616b40a484208047007c1b0801900460d8400c87eb007622a41c988b7022212444604023875e008c086803b00c6140c4dc812705362c2c47d412791ae285446d410d9012201440087f905ea0cd407d823d0fca041c0938ac514c60cf42388168807f0ebc18e401f86c2006400f810d007e22a40a9842d116222e44ad851913720a6c14588b682a700b445888c10f2a1e4c037403f861a) (ReplayFast.packedGroup 6 0xd8400689ef0096009c2e38519137201b40358191004202ea025c04b002a166c00f404b826a00540358023000e003440488ed0096011e4858559123d009648f89cb1249008e0068135002a01ac003801f06c2013401189f10191005600f8075001a0054199806f00760d845458281004a0a2405d80cb103d009600a800d03d20ccc03780470072009441683250572255c41d4075801a0054199883880df003400a8333002a1f4c006804700d300d40f4871f15160fec0ab8039059e05ac1448213014605f413082ad05560a9402f841f0636054200ac00d026a005402cc20303de0d9c0d5807b037e070c216810315ca26d456783d2808f007c00680590092011c4f880c900920d84011c43515160fec0ab8acd04220da4011817705120264051809b0299016600f8361001a10d402381b903ea27c402680c9042d01360fa8435034e02ac5648022808f003421a813503560052011c43515162b342228368803f008c09a805100d6001c006804d008e27bc02c801f02be201a00fc13500d6001c00683c7085a27bc138801f00d2171c28c851b137215a452b846311f6073c24b4069900a0a84400401f803e1ff202cc00d026a014403580070046013402389ef00b201bc1d7806880df201c060891680d307a454583fb02ae289c167821304be093c4d783c507921254187834680b3057c3fe404783ea10d44f880470192245c113891c809b008c09a805100d6001c00689151012011c18988ec808f27c4054403393de057a011c00d026a01440358007004600cc02381ff006a1c7c0108a8b07f6055c51382d3059e02940be821301460ab4130838506d20c6c02f404b93560c3421683c7035a267420289530831011e006813500a201ac0038033006a00e60f48a0e806707d421a81a71526026419d4023826a01440358007001a24541d7890b004623b42ac8295123d008e0fa8435034e08b415e833a801b04d4006802300d60144019880d124202cc0e08895166e040c01b807b11be0aec0f088f08067008c00680390b6a04d4035805100b2012c47f803311d900e602681b9026a01ac028840700ce00e4014804706b215d404288fa808f101c09a806b00a223fc07f8129008d012e1ac832d009608d44694059880e202440087fd06b20e6419481b2809b043c536404b8052101c03380848073101c40488010ff212bc0924033890a276a011c023124200344068a15121d008e09a8007001a00cc1f180590072008c0a2807502ba012a011c03900b200340118145004e0134034824500de01d610481d302e901be09a800711ea2a141cf842f110101a63d887b500de23aa026c7bb0f6e01bc47640238072016401983e3026a001c0ae800d082a008c4c7817504121e843ce804c804710543c1877f10021ff401182e3041200040388219010101660198135000e00340d4843b013200e402c836100d2009c03f83d500ea0d641cc8101160e241a03ac2c111fd01a6404830b1009016601c8135000e00cc0d4843b01320f8c203815d001a0164034802700fe01d447e83cb03b6260a03ac43b075e021c03a8907073e1992043c5670142295c083845e80ff0bc41ec822b038e05ea034c135000e05741f1843b0352026402c8801100a16fc2b38afd00e901663dd88090f6e04cc47f4039826a101c006806702560142019c407001a00cc01c8069028a0164043406980ce20e43e9882d10760d644ed8455064900e60198135000e00e403481f100fe05fc2cd891f124a129c1d2848b0c96151c0b0407f83e20ba41d9843d16220264108849c80d300e40198361026a001c0348359073201fc1ea81011202241c0ee84a7091605fc33e407f876610f43324069880e0bbc47f40398066101c09a800700ce20e441d8359073200e40f88069108205fc25384cb091613ac2e885730bbe156c2f04069873208540b68361076610f403f85d901b62c94520403990720e641ac8361080e019c1a48831007221041ea84cb091613ac2e885730bb6175c18d85dc80730d6420383b305e210f439885d9156e16742bf8411053e0dc2019c135001a01440198039012a0ebc0348245087e0934408805911e901a6006813500a200e420a8068812b201c02c88ea80d311240a24039806604d4003800d00d207c401c830f1602242404a8912807316fc2b78521013a00e2050c027029d02561d7822480eb167c4dc81db15d2263c4084069801a0c3c580813500a201a447d8277122501a609a8051080e003403382ff0b7e159c2b9835d02d2059c01cc80705d6245a019c13500a2001c00689151012247c1d7805911da2c6421e81dd124a05fc24581270936189a006c033001a27ac09a806b00a2248444a80a7121d00ce00689c101b600cc17d89eb026a01ac02889c300ce101c01c89ab01ce011c1ac839900ea01a447d809186520522034c359080e019c17f8a7f14ca15fc252404780ce242c448806911fd00e609a800d00d601444e080db00660bec4f58a45065a04bc0cc400d80720034254883c801b003401c8067080e011c4d58091012a0d641cc807507d6031203ac40706c223a4594807511e90256476892503a60d02048c40706c220e441a8b25108205cc03a40478072003409a8007006a011c0488359021a03aa048c0b70121011e41a883b04c620b2006c135000e011c006805d81ea)) (q (ReplayFast.packedGroup 6 0x9e0038009002e230400689c1000e036c0048067080e22e417f8329148222f200bc009002e001c3f5400d80120064006800702ae009c0f483fb15ca289c38d803304260984127802f000e003400b80090032009c1fd8033006a0d840f481f30fa20874194861c806b0fec0ab81e915ca084c12782610e36289c3f4802f806a016a00ec00d000e0072013c0070012003400ec15310490056003800d11620026004806b002a00741b0833300f1007601380150012005c006801c802b00240358015005e0d840088079151e01044f48a9d038e09fa020c01700120054017836100d601e4547880d10020ec4402402f802a009e05882090012005c0068007004e270406d8043005d009e4038041101100560048017001a1ff44788077001a002400b87fd138227a420388eb16520e9c00a88810212239c00181e7119d002600b8009004e051c024804b01de08c44048047085a0a2c20088ff11b60a6c285894512b6242a025c049004e001c06a802f84622452013c0270082012c41c4027801a20b42cd88ec801301240138361028e02c40778231124203bc016820903a6174c12c802f0a1e00241148527011e08bc17340278092001c06a8027028e1ed43d882e71231009e02482310096009c41e404b805a1d24285850f128a149c4d28958804f009c41c4049801a20b401680ef00da144429d80d911d9010e1b0832903e618ac01985ec80830ca407980b10dea00ee00080b1157d00ce1e1821304b62b9a017c5a90b5e16b44dc855114d604dc038402783a6082454f85130a1616b44a2822912b61eac171401d93f61ff200bc049001a001c06b8313004e005c00688eb00f2007456f823e804f02d4024800d000e0d8405e8b2903e617b200ec04d002f003400389bb1162082410e8174801b007400b800d004e2024012c0ef12fa048c288853b0c9d007e0588044803b00344dd8026802f012400b8027000e00940198361074e007c01a81a703ba266c31e8157031a07140178927086a2a2c0c7822d04820b1c137801d011613d406685ef067a20cc1a14033804a001c00f8035034e07744cd818d005e245c4938435151608dc163822c805f077431e8035038a069c02e84350296185a012c0070812085402b81a7006a077400f8181031611344e98211062e017a00bc03b004a00340138043002e201c07b880b08761fe40178a610a2216144068b1d09462af44044017801a009c0358007006603dc1d38041005e2984288853b009610ec0d8830d002e2c9c056813b03e6018a025c02f14c2144429d850b128a0e9c07b804b124e078c09f8123123d012e21a892680830e9c07b88dd087606c41868017164e02b40168061023a110c2964033801a009c00388d9122e10ec0d8830d002e2c9c18e81a1015a00bc3e487cb01de01b4019850b128a0102021c03b004a003401384070086012c3fc8a690a160884404404b804a00ec4038043801a009c0358007008603dc1d3804b087606c41868017164e02b40f9802d14c2144429d813b00c7046c08c811707d101861d380f700d600b453085110a7604ec08d811910f5012e0068027080e001c02188dd14d2142c110891e80872364534850b0a22251429d8917087606c4186831d002e2c9c1cb80ad012e0106035888f0232046c0a18aad010500ee01d8041001a010c21d823703c605c408880ed1022202440084cb03aa18a2021c00d004e03b4003804314d2142c4a2880516262022021c8150826205c02180ef146901060068027004a243407780b1008628d448f403b804a237407687f8806703bc28589450242144429d850f0a4e2504017811d011228bc2c080830272031c4e7808f00820d7c1068265050500960198025001a00ec017843507c6009c0f18acd163a128c237815b040e18bc48480f7074e161c1ac890a807710d41f181e3159a2c74237815b040e18bc46b402580660f8c21a823708ce0f8c0138649004a0c545258093122500ce0138033121e292c490403387c60034013824306d60562013c00d0076009c0358033003100ee006806b0032001c0308007117200340358019004e0fec103862e804f003402580270076001c460850d00c602cc45d8503089212244dc81db023601b412488b68097012c006806b0032001c030c7eb003e22fa025c00d00d6006400388c111722cac10389d2801b003402580b5000e012405e8061086a17ca025c061001a001c028804b1486006c0dc836103e6012405e81fb00f602cc19488a9086a2b345008211163a070c237819f0512091c0aa88b680c30034024800700de06e405e8061016601d403c891880c3001c0068049017a018405a8075001a018405a8007009201bc05e81b900f223640f085e703ae23f44d68999111d01862038007001a01bc033805100fe02040fb807b021221e43c9879500c1020600388b680ff00a40428359117901d61b08af680c302cc0148329080e019c1ad80e900c101be006804d828e012c05a83a7000e012405e80448097001c41240458be617ac18d85ee803f069c01a8044802b038c08e8ad506dd00360068015003d0116186843b129a01145604015800e06e400a8824803f06e40a3400d800e00341b0801f017a07cc3f5802386521cea00fca450032005641a839d107100360a38079148a201a003c023026a00540358007003e) (ReplayFast.packedGroup 6 0x724041800480070d84035801c80030004005800d001e073400181950012018c4cc80108007000c02e400f806600340058001001e01f4008c04700ed003e031800b00060004006805d015e00e4544857f0b06003c29389ce801b003403881b900650036006807100c6002c0088000801b002c0008003133201c40fe80db001a017403b8061015e0d6c25383a905c216c2006c00300ba002c09a8001000601dc0578015001a016a00ac361086e07cc05e83290d6100460e880f9002d002e01d800b020601ec0f08001006600e41ac85b500c603fc048400b865a002c038806300ee00040748014801716d401d40018006017403580510062008c008800b000201d401580b5026a000c05e80450d4e0eac21b80568017000c05a800b086e04d44db400b80662a3c03182dd026a000c17c8674800300c4035800b07c60144008800100fd002e018800300d6014400f802300ba00cc0ca81cd02ba002c03082e100a5002e1d684370056002c39f83a1121500c60188a6f004500c6011806b00a21ccc031803700ee0adc01c40038062008c4e080db080e000c01b8039007627844f5857f069e01da001c031004627040018b2f00e1000e1d38047000601dc08480628063270403583610216014401b8039055e01da000c00100b500ae0158001800200da015c02b006e002e038806b032a002a015c05d061a016a005c0670002016c0e6802b00c6002c0288aeb000e168401880ff0652149c29f81628017018c0e6800100b6085409a82dd00160174186800707121c5c389843705f100ae2da8a8703d600ec05e80b10d360ffc34e401f80ce00740374013874e007a005c02b007a0b742a6804e80030cb41eb800112f615b427e838700e100061eb803d002601c4000800b032e0f042a283b48027079c4f4805c801f004c0078554810b0ca40114083815e15042a184c50a0e0592003c0070611020600386f280ff001c4314079800e1e3a03bc00710a101d6003885a80e3001c42e406f800e21da033c0071035018e003886480c3001c439405f800e21c202ec0070fb9016e003886c80af001c42f404d800e1e2a025c1cf07420c42024c3f7146d011e1d380b100620ca424340438836142c2b285130b5a169401680fb03b601942038af307ae2ba45778a3b14360c144bf842509320c7c1de83bf05861332020c00715de219a01dc00710a900e6003886a806f001c4334035800e21ba019c00710c1009621d8a8c8047001c434401d8022014200cc43103da2aa200ac4af0029005e57584af05ba00242d181930abe08ec4ca400995d60b7410d4007804a001c004880f000e005c00e89fb00310026003891b000e203c0198023001200cc01a83af003a001c083837b13da0c8449189311222241419a839f01f61afa01ac009004e0072019c00913860062013c4bf02262c22011c0071246244417a8896803b001c00e80270046203a013c0070012270c4f5891b1222225c0538922803b001c00e891b003203f448882a312450076003801d101e0096003802392222854491401d80320074003892d1222008c4798009075e00cc2e98a63020e142c238832f128a023416a8a4c8047001c4888439003203b44918007125200241d782f50b7a225c2b5816714c615e40dd8327052624c200ec023004e006407a8007004a23cc01a8007003900d60048ac50067074c0038480804b001c21e843b126224a424580251236129c1d2876f07ba0fe41fe87670ec60f9c3764025800e00944884027804600640038911004a246c33c866506ca195a012c00700122b1444b800705ea248a011c009075e001c41f801d9236005e2cd8922802b00c4194847e801b066c10f4009800e230c00480b1000e008a004c00913f60052004c007125a003400b8009000e007448d400d801a0092004c017001a009c0048033000e00d43958896806b001c4074033800e200c4d6888a8013009c004800d002e085405880bd00660b74078810b0d0e0be416883ad06720dfc346868b04f20d143474033800e009c058800d10060f9447f4027802e00340048a9d004a0b7410a8007025a00cc2ff825108b5009600389048013001c012800d002e006421380b1001100961d08922801303bc00480710246144447f853b07450036003800d0162009c0068025006a2a1c05e4035800e114c08b8034804f07cc01385ec806b07cc01385f6804b2664003800d004a02c40038027006a00ec51a4035800e248a013c3291235009607780f310910036012800d022a270405e8007016204b401985e2804b2664006c007125a001c01280270162003416d80170032174c288853b0272047401a4025801a005c10a81bb05da094c4c3400d804a003201ac007112d0036003800d000e009c0588823013e212a019c11d02462282013c0ef01ba208a012c017000e009c17081bb109e009449b4027816217a43a580bf0262261a00ec0f9074e02c419482dd0281005e00e8017000e00545228733101e26b444b402392460f944074015802a006200bc017003b001c4794017802e00545228019800e20fa00bc007123607cc05e8022802b001c006c0251245002636e8070800f0074004800d00a201ac00c8017002a001c20080d1117d0076004800d00a201ac00e400d801a005c4fd8026805f00dc512820115160fec0ab84330071))) (q (q (ReplayFast.packedGroup 4 0xe84004805b00be00dc19a8a1b0ad615e41aa826d064e01841d684b306f10026216800300ce03bc07680b10066012c004806300ee12fc0dd838d00c201c453c86db0905002e01c801300b602c400b80ed0066002c03380ef005a2a0402580090a22018c03b853b037629e4030401780ba00540058066802b00e40c280368027004c03383e3081200e409a83a10162005402e80bd002e03c40318a6f151e00cc04080c3036a2b4c34c40178052005c08586890d1a0c6c2f94017807204d403b812d05ee022451b86810d2614c44a0811506ee149c29b80630d2a023c14e813c802b2a744e0807701b60022009c05f005a03bc01c806d0a16159450d8036802300e401b8435054e078c50681710ef60182007c05f001b000400180348017000402f4009823e0122003c1d31372167c0398a7501b6279a002c05f010228ea001c05f0006288c521801b03f6070c21a8b1d0566018c00181b900e208f400181b9159a10d458e8a231486006c0fd81c3056606fc108819f093e033c05c846f048e0164538805d004600ec05781f3017a0ca434f400383de27a402e81ef13d200bc00283e300b200ec00180bd0026008a002c02f006607bc02c805b007610b44ab841f0776128c0028019004212fc030807700460e9406e8054800b01c40ca8063000e) (ReplayFast.packedGroup 3 0xebc0038035001200dc14a8a1500b900260038035000600ec019803900b6002401b805f07ae286c2b684fd00d201c40cb82c507e20eec2458061086213ea004c007006a000c01d83af00ba003c033800b006600240e7802700c5002600484968017039407d85ab00c5002602d89a30065001e0018039001e019c01d803300be002402d802d075e00dc50d80070acd002602f8033080e074c01683af001226ac0308037073e001c13b84cb05fe0cd42c48063072a0d4c08d898700ed002602f840703a600b403283af00ba1aac4c1850b09462b1403b835d0081000e00580350006019c004801500b9002601a80390162)) (q (ReplayFast.packedGroup 2 0x17c01c839906b2003453980668003001c0018039001200ec0008a15006d000601a805f0002019c1d7804d00f20174012803700b60a140218a1b040e018c2b3840f0b3e01c40ec80048013001c001803b00be0ebc01c8435007e002402e802500b6004423e824d00c1002601b8a150071001e00180390076) (ReplayFast.packedGroup 0 0x40118001010a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15511 : (runProg 6 (evenMask 217) (s15511,get4 s15511 0) p15511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6829 u34 34) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1140,Z2696,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z7333 u34 34) u98 98),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1447,(R u121 (R u91 Z3029 91) 121),Z4904⟩,⟨⟨Z691,(R (R Z7693 u34 34) u98 98),Z691,Z691⟩,(R u37 (R u1 Z1677 1) 37),Z3351,Z5481⟩,⟨Z932,(R (R Z2380 u102 102) u109 109),Z3743,(R (R Z5990 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1242,(R (R Z2804 u102 102) u117 117),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z7390 u111 111) u119 119),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1516,(R u121 Z3144 121),Z4985⟩,⟨⟨Z729,(R (R (R Z7760 u34 34) u98 98) u111 111),Z729,Z729⟩,(R u121 Z2093 121),Z3390,Z5677⟩,⟨Z1021,(R u44 Z2442 44),Z3813,(R (R Z6455 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7000 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1355,(R u57 Z2929 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z7450 u34 34) u98 98),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u27 Z1570 27),Z3206,Z5199⟩,⟨(R Z803 u8 8),(R u44 Z2226 44),Z3493,(R Z5771 u36 36)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2554,Z3868,(R (R Z6555 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z7108 u34 34) u71 71) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1391 91),(R u57 Z2947 57),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z7530 u34 34) u98 98),Z674,Z674⟩,Z1626,Z3274,(R Z5377 u36 36)⟩,⟨Z901,Z2329,Z3613,Z5840⟩,⟨(R u85 Z1124 85),(R (R Z2646 u99 99) u119 119),Z4727,(R (R Z6743 u71 71) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6843 u34 34) u98 98) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1158,Z2753,(R (R (R Z4780 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z7349,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u85 Z1481 85),Z3052,(R Z4911 u36 36)⟩,⟨⟨Z705,(R (R (R Z7735 u34 34) u98 98) u99 99),Z705,Z705⟩,(R (R Z1788 u36 36) u39 39),Z3359,Z5496⟩,⟨(R u91 Z967 91),Z2392,Z3752,(R (R Z6062 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z6949 u34 34) u98 98),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1251 u72 72),(R (R Z2830 u39 39) u56 56),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7401 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1530,Z3173,(R Z5018 u36 36)⟩,⟨⟨Z753,(R (R (R Z7764 u34 34) u98 98) u119 119),Z753,Z753⟩,(R u44 (R u10 Z2130 10) 44),Z3417,(R Z5710 u36 36)⟩,⟨Z1028,Z2451,Z3820,Z6518⟩⟩,⟨⟨⟨Z141,(R Z7025 u119 119),Z141,Z141⟩,(R u27 Z1377 27),(R u121 Z2933 121),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72)⟩,⟨⟨Z640,Z7475,Z640,Z640⟩,(R u91 Z1584 91),Z3211,Z5215⟩,⟨Z816,(R u44 Z2233 44),Z3545,(R Z5780 u36 36)⟩,⟨Z1106,Z2585,Z3876,Z6661⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7131 u34 34) u71 71) u98 98),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1399 27),(R u121 Z2974 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u10 Z678 10),(R (R (R Z7643 u34 34) u98 98) u99 99),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1646,Z3283,Z5391⟩,⟨Z908,Z2345,Z3645,(R Z5847 u56 56)⟩,⟨(R u85 Z1128 85),Z2656,(R (R Z4740 u8 8) u72 72),Z6781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6847 u34 34) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1176 85),(R (R Z2777 u38 38) u56 56),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z481 10),(R (R (R Z7357 u34 34) u98 98) u111 111),(R u10 Z481 10),(R u10 Z481 10)⟩,Z1496,Z3100,Z4922⟩,⟨⟨Z712,(R (R (R (R Z7739 u34 34) u98 98) u99 99) u119 119),Z712,Z712⟩,(R u37 Z1883 37),Z3376,Z5591⟩,⟨Z985,(R Z2404 u39 39),Z3756,(R Z6276 u111 111)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z6982 u34 34) u98 98),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u57 (R u27 Z1267 27) 57),(R u104 Z2899 104),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z7424 u34 34) u98 98),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1535,Z3181,(R Z5025 u56 56)⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R (R Z7768 u34 34) u98 98) u119 119),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,(R (R Z2168 u74 74) u98 98),Z3445,(R Z5734 u56 56)⟩,⟨Z1034,Z2477,Z3830,(R (R Z6545 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z7058 u34 34) u71 71) u98 98),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1381 91),(R u121 Z2938 121),(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),Z7506,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1591 91),(R Z3259 u119 119),Z5321⟩,⟨(R Z827 u72 72),(R u44 Z2242 44),Z3551,Z5793⟩,⟨Z1110,(R Z2591 u98 98),Z3888,Z6716⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1422 91),(R u121 Z2978 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),(R (R Z7649 u34 34) u98 98),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1652,Z3302,Z5417⟩,⟨Z918,(R Z2353 u38 38),Z3661,Z5851⟩,⟨Z1132,(R (R Z2672 u36 36) u56 56),(R (R Z4745 u8 8) u72 72),Z6789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1225 u8 8) u56 56),(R (R Z2800 u102 102) u117 117),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R (R Z7361 u34 34) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1507,(R u57 Z3111 57),Z4946⟩,⟨⟨(R Z723 u74 74),(R (R Z7756 u34 34) u98 98),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u104 (R u103 Z2045 103) 104),Z3384,(R Z5628 u56 56)⟩,⟨Z1005,(R u44 Z2436 44),Z3799,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6996 u34 34) u98 98) u111 111),Z88,Z88⟩,(R u121 (R u91 Z1296 91) 121),Z2903,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z608,(R (R (R Z7444 u34 34) u98 98) u99 99),Z608,Z608⟩,Z1539,Z3201,Z5039⟩,⟨(R Z798 u8 8),(R (R Z2219 u108 108) u111 111),Z3470,(R Z5761 u36 36)⟩,⟨Z1041,(R u121 Z2529 121),Z3859,(R (R (R Z6550 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨Z187,(R Z7076 u71 71),Z187,Z187⟩,(R u91 Z1387 91),(R u121 Z2942 121),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7525 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u91 Z1598 91),Z3267,Z5366⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2278 37),Z3589,(R Z5803 u56 56)⟩,⟨Z1114,Z2618,(R Z4659 u56 56),Z6730⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7297 u34 34) u98 98),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1427 91),(R u121 Z2982 121),(R (R (R Z4899 u8 8) u56 56) u72 72)⟩,⟨⟨Z687,Z7675,Z687,Z687⟩,Z1656,Z3315,Z5436⟩,⟨Z928,(R (R Z2376 u102 102) u109 109),Z3668,Z5862⟩,⟨Z1136,Z2684,(R (R Z4761 u8 8) u72 72),(R (R Z6796 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6837 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1141,Z2698,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z7343 u34 34) u98 98),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R Z1469 u21 21),(R u121 (R u91 Z3038 91) 121),Z4907⟩,⟨⟨Z699,(R (R Z7694 u34 34) u98 98),Z699,Z699⟩,(R u37 (R u1 Z1678 1) 37),Z3352,Z5487⟩,⟨Z933,Z2385,Z3745,(R (R Z5991 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6930 u119 119),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1245,Z2824,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),Z7392,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1526,Z3158,(R Z5013 u36 36)⟩,⟨⟨Z733,(R (R (R (R Z7761 u34 34) u98 98) u111 111) u119 119),Z733,Z733⟩,(R u121 Z2100 121),Z3412,Z5691⟩,⟨Z1025,Z2445,Z3814,(R (R Z6493 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7004 u99 99) u111 111),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1356 u74 74),(R u121 Z2930 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z7451 u34 34) u98 98) u119 119),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u27 Z1571 27),Z3207,Z5201⟩,⟨Z809,(R u44 Z2227 44),Z3495,(R Z5774 u36 36)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2568,Z3873,(R (R Z6558 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z7112 u71 71),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1393 91),(R u57 Z2948 57),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z675,(R Z7552 u111 111),Z675,Z675⟩,Z1635,Z3276,(R (R Z5378 u36 36) u56 56)⟩,⟨Z904,Z2332,Z3620,Z5841⟩,⟨(R u85 Z1125 85),Z2647,(R (R Z4734 u8 8) u72 72),Z6768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6844 u34 34) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1167,Z2771,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z7351 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1482 85),(R u44 Z3069 44),Z4913⟩,⟨⟨Z706,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z706,Z706⟩,(R Z1791 u39 39),Z3372,Z5498⟩,⟨(R u91 Z971 91),Z2398,Z3753,(R (R (R Z6129 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6953,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1252 u72 72),(R (R Z2831 u39 39) u56 56),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),Z7405,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1532,Z3174,Z5021⟩,⟨⟨(R Z771 u71 71),(R (R Z7765 u34 34) u98 98),(R Z771 u71 71),(R Z771 u71 71)⟩,(R (R Z2164 u98 98) u108 108),Z3420,(R Z5712 u36 36)⟩,⟨Z1029,(R u44 Z2454 44),Z3823,(R (R (R Z6533 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7029 u111 111) u119 119),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1378 91),(R u121 Z2934 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z642,Z7476,Z642,Z642⟩,(R u91 Z1585 91),Z3219,Z5221⟩,⟨Z822,(R u44 Z2235 44),Z3546,(R (R Z5783 u36 36) u56 56)⟩,⟨Z1107,(R Z2588 u98 98),Z3879,Z6663⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),Z247,Z247⟩,(R u27 Z1402 27),(R u121 Z2975 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z679,(R (R Z7646 u34 34) u98 98),Z679,Z679⟩,Z1647,(R Z3285 u56 56),Z5397⟩,⟨Z909,Z2348,Z3647,(R Z5848 u56 56)⟩,⟨(R u85 Z1129 85),Z2662,(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z6783 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6850 u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1199 u71 71) u119 119),(R (R Z2779 u38 38) u56 56),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u10 Z482 10),(R (R Z7358 u34 34) u98 98),(R u10 Z482 10),(R u10 Z482 10)⟩,Z1500,(R Z3101 u108 108),Z4930⟩,⟨⟨Z713,(R (R (R Z7740 u34 34) u98 98) u99 99),Z713,Z713⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3378,(R Z5598 u36 36)⟩,⟨Z989,(R Z2406 u39 39),Z3757,(R (R Z6309 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6986,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2900,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z7425 u99 99),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1536,Z3198,Z5026⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7783 u99 99),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3446,Z5736⟩,⟨Z1035,(R u104 Z2481 104),Z3837,(R (R Z6546 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z7065 u71 71),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1383 91),(R u121 Z2939 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7512 u34 34) u98 98),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1592 91),(R (R Z3262 u111 111) u119 119),Z5334⟩,⟨(R Z829 u72 72),(R u44 (R Z2244 u36 36) 44),Z3572,Z5796⟩,⟨Z1111,(R Z2592 u98 98),Z3891,(R (R Z6721 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z7136 u34 34) u71 71) u98 98),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1423 91),(R u121 Z2979 121),(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 Z684 10),(R (R (R Z7650 u34 34) u98 98) u119 119),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1653,Z3303,Z5423⟩,⟨Z920,(R Z2354 u38 38),Z3663,(R Z5853 u56 56)⟩,⟨Z1133,(R (R Z2673 u36 36) u56 56),(R (R (R Z4747 u8 8) u56 56) u72 72),Z6790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1227 u8 8) u56 56),(R Z2801 u117 117),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R Z7367 u99 99),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1510,(R u57 Z3112 57),(R Z4956 u36 36)⟩,⟨⟨Z724,(R (R (R Z7757 u34 34) u98 98) u119 119),Z724,Z724⟩,(R u104 Z2054 104),Z3385,Z5636⟩,⟨Z1008,Z2438,Z3800,(R (R Z6363 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6997 u34 34) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1307,(R u104 Z2904 104),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R Z612 u74 74),(R (R Z7447 u34 34) u98 98),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1544,Z3202,Z5082⟩,⟨(R Z799 u8 8),(R (R Z2220 u99 99) u108 108),Z3472,(R Z5765 u36 36)⟩,⟨(R u85 Z1070 85),Z2541,Z3860,(R (R (R Z6551 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7083 u71 71),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1388 91),(R u121 Z2943 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z671,(R (R (R Z7526 u34 34) u98 98) u111 111),Z671,Z671⟩,Z1606,Z3268,Z5370⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z2285 37),Z3591,(R Z5811 u56 56)⟩,⟨Z1115,(R (R Z2641 u99 99) u119 119),Z4667,(R Z6733 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z7310 u34 34) u98 98),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1428 91),(R u57 (R u27 Z3003 27) 57),(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 Z688 10),(R (R (R Z7688 u34 34) u98 98) u99 99),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1657,Z3316,Z5438⟩,⟨Z929,(R (R Z2377 u102 102) u109 109),Z3670,(R Z5865 u56 56)⟩,⟨Z1137,Z2688,(R (R Z4765 u8 8) u72 72),Z6800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z6839 u34 34) u98 98) u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1147,Z2699,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z326 u39 39),(R Z7344 u99 99),(R Z326 u39 39),(R Z326 u39 39)⟩,Z1470,(R u121 (R u91 Z3040 91) 121),Z4908⟩,⟨⟨Z700,(R (R (R Z7695 u34 34) u98 98) u119 119),Z700,Z700⟩,(R (R Z1786 u36 36) u39 39),Z3353,Z5493⟩,⟨Z935,Z2388,Z3746,(R Z6009 u111 111)⟩⟩,⟨⟨⟨Z35,(R (R Z6936 u34 34) u98 98),Z35,Z35⟩,(R Z1248 u72 72),(R (R Z2827 u39 39) u56 56),(R (R (R Z4809 u8 8) u56 56) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z7395 u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1527,Z3166,(R Z5014 u36 36)⟩,⟨⟨Z739,(R (R (R Z7762 u34 34) u98 98) u111 111),Z739,Z739⟩,(R u121 Z2106 121),Z3413,Z5696⟩,⟨Z1026,(R u44 Z2447 44),Z3816,(R (R Z6494 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7008 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1357 u74 74),(R u121 Z2931 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z621,(R Z7455 u99 99),Z621,Z621⟩,(R u27 Z1572 27),Z3208,Z5208⟩,⟨Z810,(R u44 Z2229 44),Z3496,(R Z5776 u36 36)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2574,Z3874,(R (R (R Z6562 u34 34) u98 98) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z7118 u34 34) u71 71) u98 98),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1395 27),(R u57 Z2952 57),(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 Z676 10),Z7554,(R u10 Z676 10),(R u10 Z676 10)⟩,Z1642,Z3277,(R Z5379 u36 36)⟩,⟨Z905,Z2341,Z3642,(R Z5843 u56 56)⟩,⟨(R u85 Z1126 85),Z2649,(R (R Z4735 u8 8) u72 72),(R (R Z6769 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6845 u34 34) u98 98),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1168,(R (R Z2774 u38 38) u56 56),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7353 u34 34) u98 98) u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1487 85),Z3074,Z4914⟩,⟨⟨Z707,(R (R (R Z7737 u34 34) u98 98) u99 99),Z707,Z707⟩,(R u104 Z1863 104),Z3373,(R Z5562 u56 56)⟩,⟨(R u91 Z977 91),Z2401,Z3754,(R (R (R Z6130 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z6972 u34 34) u98 98),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R Z1253 u72 72),(R u104 Z2897 104),(R (R (R Z4822 u8 8) u56 56) u72 72)⟩,⟨⟨Z565,(R Z7406 u111 111),Z565,Z565⟩,Z1533,Z3175,Z5022⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R (R Z7766 u34 34) u98 98) u119 119),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3441,(R Z5714 u36 36)⟩,⟨Z1031,(R u104 Z2475 104),Z3824,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7030 u111 111),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1379 91),(R u121 Z2936 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z643,(R Z7479 u111 111),Z643,Z643⟩,(R u91 Z1586 91),Z3234,Z5282⟩,⟨(R Z824 u72 72),(R u44 Z2236 44),Z3547,Z5789⟩,⟨Z1108,Z2589,Z3881,(R Z6688 u111 111)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z7133 u34 34) u71 71) u98 98),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u27 Z1403 27),(R u121 Z2976 121),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z681,(R (R (R Z7647 u34 34) u98 98) u111 111),Z681,Z681⟩,Z1648,(R Z3288 u56 56),Z5401⟩,⟨Z911,(R Z2350 u38 38),Z3649,(R Z5849 u56 56)⟩,⟨(R u85 Z1130 85),(R (R Z2668 u36 36) u56 56),(R (R Z4742 u8 8) u72 72),(R Z6784 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6853 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1201,Z2790,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u10 Z484 10),(R (R Z7359 u34 34) u98 98),(R u10 Z484 10),(R u10 Z484 10)⟩,Z1501,(R Z3102 u108 108),Z4935⟩,⟨⟨Z717,(R (R (R Z7754 u34 34) u98 98) u111 111),Z717,Z717⟩,(R u104 (R u103 Z2042 103) 104),Z3380,Z5601⟩,⟨Z1001,(R Z2407 u39 39),Z3789,(R (R Z6311 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u104 Z2901 104),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),Z7428,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1537,Z3199,Z5029⟩,⟨⟨Z777,(R Z7833 u111 111),Z777,Z777⟩,(R u44 Z2175 44),Z3449,Z5741⟩,⟨Z1038,(R u57 Z2490 57),Z3841,(R (R Z6547 u34 34) u98 98)⟩⟩,⟨⟨⟨Z176,(R (R (R Z7072 u34 34) u71 71) u98 98),Z176,Z176⟩,(R u91 Z1384 91),(R u121 Z2940 121),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7516,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u91 Z1596 91),(R (R Z3263 u111 111) u119 119),Z5346⟩,⟨(R u65 Z859 65),(R u44 (R Z2245 u36 36) 44),Z3574,(R Z5798 u56 56)⟩,⟨Z1112,(R Z2593 u98 98),Z4155,(R Z6726 u111 111)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7139 u71 71) u99 99),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1424 91),(R u121 Z2980 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z685,(R (R Z7651 u34 34) u98 98),Z685,Z685⟩,Z1654,Z3306,Z5424⟩,⟨Z924,(R Z2355 u38 38),Z3665,Z5860⟩,⟨Z1134,Z2676,(R (R (R Z4758 u8 8) u36 36) u72 72),Z6794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,(R (R Z2802 u102 102) u117 117),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),Z7385,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,(R u121 Z3132 121),(R Z4962 u56 56)⟩,⟨⟨Z726,(R (R Z7758 u34 34) u98 98),Z726,Z726⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3386,Z5641⟩,⟨Z1011,Z2439,Z3810,(R (R Z6453 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6998 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u10 Z1324 10),(R u104 Z2905 104),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z7448 u34 34) u98 98) u111 111),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1552,Z3203,Z5119⟩,⟨Z800,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3489,(R Z5769 u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2542,Z3861,(R (R Z6553 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z7085 u34 34) u71 71) u98 98),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1389 91),(R u121 Z2944 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),(R (R Z7527 u34 34) u98 98),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1620,Z3270,Z5372⟩,⟨Z883,(R u37 Z2291 37),Z3596,Z5820⟩,⟨(R u85 Z1122 85),(R Z2642 u119 119),(R Z4715 u56 56),(R (R (R Z6738 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7314,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1429 91),(R u57 (R u27 Z3012 27) 57),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u10 Z689 10),(R (R Z7691 u34 34) u98 98),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1658,Z3326,Z5458⟩,⟨Z930,(R Z2378 u109 109),Z3729,(R Z5870 u56 56)⟩,⟨Z1138,Z2691,(R (R Z4766 u8 8) u72 72),(R (R Z6819 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6842 u34 34) u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1148,(R u37 Z2703 37),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z7347,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u85 Z1475 85),(R u121 (R u91 Z3041 91) 121),Z4910⟩,⟨⟨Z701,(R (R Z7696 u34 34) u98 98),Z701,Z701⟩,(R (R Z1787 u36 36) u39 39),Z3357,Z5494⟩,⟨(R u27 Z945 27),Z2389,Z3749,(R Z6011 u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6940,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1250 u72 72),(R (R Z2829 u39 39) u56 56),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),Z7396,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1529,Z3172,(R (R Z5017 u36 36) u56 56)⟩,⟨⟨Z751,(R (R Z7763 u34 34) u98 98),Z751,Z751⟩,Z2117,Z3415,(R Z5709 u36 36)⟩,⟨Z1027,(R u44 Z2448 44),Z3817,(R (R Z6495 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1358 u74 74),(R u121 Z2932 121),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z639,(R Z7457 u99 99),Z639,Z639⟩,(R u91 Z1580 91),Z3210,Z5214⟩,⟨Z815,(R u44 Z2230 44),Z3508,(R (R Z5779 u36 36) u56 56)⟩,⟨Z1095,Z2580,Z3875,(R (R Z6566 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1396 27),(R u121 Z2973 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u10 Z677 10),(R (R Z7633 u34 34) u98 98),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1644,Z3280,Z5384⟩,⟨Z906,Z2342,Z3644,Z5845⟩,⟨(R u85 Z1127 85),Z2651,(R (R Z4736 u8 8) u72 72),Z6776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u85 Z1175 85),(R (R Z2776 u38 38) u56 56),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u10 Z480 10),(R (R Z7356 u34 34) u98 98),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u85 Z1493 85),(R Z3099 u108 108),Z4918⟩,⟨⟨Z711,(R (R (R Z7738 u34 34) u98 98) u99 99),Z711,Z711⟩,(R (R (R Z1868 u98 98) u99 99) u108 108),Z3375,(R Z5568 u56 56)⟩,⟨(R u91 Z980 91),(R Z2403 u39 39),Z3755,(R (R (R Z6131 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6976,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u27 Z1258 27) 57),Z2898,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),Z7410,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1534,Z3178,Z5023⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R Z7767 u34 34) u98 98),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3443,Z5732⟩,⟨Z1032,(R u104 Z2476 104),Z3825,(R (R (R Z6535 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z7036 u119 119),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1380 91),(R u121 Z2937 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z647,(R (R Z7502 u34 34) u98 98),Z647,Z647⟩,(R u91 Z1590 91),(R (R Z3258 u111 111) u119 119),Z5292⟩,⟨(R Z825 u72 72),(R u44 Z2239 44),Z3550,Z5790⟩,⟨Z1109,(R Z2590 u98 98),Z3883,Z6698⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7134 u34 34) u71 71) u98 98),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1421 91),(R u121 Z2977 121),(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 Z682 10),(R (R Z7648 u34 34) u98 98),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1651,Z3294,Z5415⟩,⟨Z913,(R Z2351 u38 38),Z3651,Z5850⟩,⟨(R u85 Z1131 85),(R (R Z2670 u36 36) u56 56),(R (R Z4744 u8 8) u72 72),Z6787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6875 u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1224 u8 8) u56 56),Z2794,(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨⟨(R u10 Z485 10),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u10 Z485 10),(R u10 Z485 10)⟩,Z1504,(R Z3103 u108 108),Z4937⟩,⟨⟨(R Z719 u74 74),(R (R Z7755 u34 34) u98 98),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u104 (R u103 Z2043 103) 104),Z3382,(R (R Z5613 u36 36) u56 56)⟩,⟨Z1002,Z2435,Z3794,(R (R Z6361 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6995 u34 34) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u104 Z2902 104),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z596,(R (R Z7434 u34 34) u98 98),Z596,Z596⟩,Z1538,Z3200,Z5033⟩,⟨⟨Z780,(R (R Z7848 u111 111) u119 119),Z780,Z780⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3469,(R (R Z5757 u36 36) u56 56)⟩,⟨Z1039,(R u121 Z2516 121),Z3854,(R (R (R Z6549 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨Z182,(R (R Z7073 u71 71) u99 99),Z182,Z182⟩,(R u91 Z1385 91),(R u121 Z2941 121),(R (R (R Z4872 u8 8) u56 56) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z7522 u34 34) u98 98) u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u91 Z1597 91),Z3264,Z5354⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 (R Z2248 u36 36) 44),Z3577,Z5799⟩,⟨Z1113,Z2600,(R Z4583 u36 36),Z6727⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z7159 u71 71),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1426 91),(R u121 Z2981 121),(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨Z686,(R Z7654 u99 99),Z686,Z686⟩,Z1655,Z3314,Z5425⟩,⟨Z925,Z2371,Z3666,Z5861⟩,⟨Z1135,Z2678,(R (R Z4759 u8 8) u72 72),Z6795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6922 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1240,(R (R Z2803 u102 102) u117 117),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z7389 u111 111),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1514,(R u121 Z3138 121),Z4982⟩,⟨⟨Z728,(R (R (R Z7759 u34 34) u98 98) u111 111),Z728,Z728⟩,(R u57 Z2076 57),Z3388,Z5656⟩,⟨Z1018,(R u44 Z2441 44),Z3811,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1354 u74 74),(R Z2907 u119 119),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7449 u34 34) u98 98),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u27 Z1565 27),Z3204,Z5165⟩,⟨(R Z801 u8 8),(R u44 Z2224 44),Z3491,(R (R Z5770 u36 36) u56 56)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2552,Z3866,(R (R Z6554 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z7094 u71 71),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1390 91),Z2946,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z673,(R (R Z7528 u34 34) u98 98),Z673,Z673⟩,Z1621,Z3271,(R Z5376 u36 36)⟩,⟨Z896,(R u37 Z2296 37),Z3602,Z5822⟩,⟨(R u85 Z1123 85),(R (R Z2645 u99 99) u119 119),Z4723,(R Z6742 u71 71)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z7315 u111 111),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u91 Z1430 91),(R u57 (R u27 Z3014 27) 57),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u10 Z690 10),(R (R (R Z7692 u34 34) u98 98) u111 111),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u37 (R u1 Z1672 1) 37),Z3331,(R Z5466 u36 36)⟩,⟨Z931,(R (R Z2379 u102 102) u109 109),Z3742,(R (R Z5989 u34 34) u98 98)⟩,⟨Z1139,Z2692,(R (R Z4773 u8 8) u72 72),Z6823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15511 ok15511)
