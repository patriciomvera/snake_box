import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8707863076682223829000) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 103365904662576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9740205152083657170950) (lf 1144021517937393688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941189316623) (lf 138551351017536) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 6051225688587089690638) (lf 14698602707) (lf 14698602707)) (lf 8389615675)) (node (node (lf 88520954929289) (lf 954870335063883822) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 9297969755648862617644) (lf 1515671) (lf 1515671)) (node (lf 138553499271380) (lf 107762474844186) (lf 138553499271380) (lf 138553499271380)) (lf 3178765)) (node (node (lf 122608365592719) (lf 1008916280780783688) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 8781280757807751200776) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497435301) (lf 108862657576996) (lf 130307497435301) (lf 130307497435301)) (lf 3350935))) (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 117658348077086) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 7231817308207136849932) (lf 13490512069) (lf 13490512069)) (node (lf 62129856716849) (lf 8781713125362212110384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1206980094170578948) (lf 1080949681804935196) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071953480082833550) (lf 138554572243056) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967038151) (lf 7231862345302922264590) (lf 14967038151) (lf 14967038151)) (lf 16980598973)) (node (node (lf 8043618172539944263818) (lf 1026919680415924276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8781496940485470027802) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375385)) (node (node (lf 53330676293657) (lf 1026937276360065108) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 7674539163777948139528) (lf 12953575611) (lf 12953575611)) (node (lf 130857387475110) (lf 8707709969688055742500) (lf 130857387475110) (lf 130857387475110)) (lf 3178833))) (node (node (node (lf 106501) (lf 16644595832) (lf 106501) (lf 106501)) (node (lf 828759099802173604) (lf 105564659515436) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 6936714439023520940044) (lf 1794243) (lf 1794243)) (node (lf 1666398940121808978) (lf 114362363281476) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 86871016292486) (lf 1144021518340046878) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124835161333661736) (lf 7084360458003596869660) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101239449) (lf 8707655914397899292686) (lf 15101239449) (lf 15101239449)) (lf 8523849841)) (node (node (lf 103914654638235) (lf 1035930178205564986) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 9372026952319524274228) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457250336) (lf 8781713113267584204826) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359011)) (node (node (lf 8265006124671624773784) (lf 1026943873429831776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362477601) (lf 96766150443016) (lf 4362477601) (lf 4362477601)) (node (lf 13429734148749317144620) (lf 107763951239216) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 900803497686532120) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 131953475846196) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 8191147079233580695564) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 8781650092559614853200) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981059645284696068) (lf 810742500255236140) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1080969475564863656) (lf 8264916056523206393896) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1827035) (lf 87971265249306) (lf 1827035) (lf 1827035)) (lf 8121098305)) (node (node (lf 52228882915343) (lf 1026927930309902400) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 9372026969911710318676) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 8781496943784004911136) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 88255274414894044227608610) (lf 1080990363735162982) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 7305757404690416893960) (lf 1614019) (lf 1614019)) (node (lf 1135039063399415980) (lf 129755526299716) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3211631)))) (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 92369446043676) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 8781713103371979554824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 8707746005082144538672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900803497552822404) (lf 878296495806578716) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61027123585039) (lf 131954818023496) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852433477) (lf 84671925010446) (lf 7852433477) (lf 7852433477)) (lf 16980598971)) (node (node (lf 10805780617) (lf 1035935128356700206) (lf 10805780617) (lf 10805780617)) (node (lf 104465954029718) (lf 9371783753541599313964) (lf 104465954029718) (lf 104465954029718)) (node (lf 138553499222172) (lf 1261594) (lf 138553499222172) (lf 138553499222172)) (lf 3293453)) (node (node (lf 8191210140627843104910) (lf 1080973871060746312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 78074452492296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1062975421309026468) (lf 129753378816036) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178821))) (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 84671790792716) (lf 14027399365) (lf 14027399365)) (node (lf 7583965233) (lf 108864268189756) (lf 7583965233) (lf 7583965233))) (node (node (lf 774704907278172292) (lf 810734803673841694) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 96766553096206) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980484285)) (node (node (lf 2214830107) (lf 1080971125033140276) (lf 2214830107) (lf 2214830107)) (node (lf 12416524441) (lf 8265006131814288850990) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 8707745992987516633114) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 10625756967207516225560) (lf 1080980471888609364) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 6936696422425988169736) (lf 12819325103) (lf 12819325103)) (node (lf 8255283307) (lf 8191237164420267802660) (lf 8255283307) (lf 8255283307)) (lf 3293521))) (node (node (node (lf 565253) (lf 17047249022) (lf 565253) (lf 565253)) (node (lf 828759099802157192) (lf 131952938975276) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925259) (lf 96766418878476) (lf 1925259) (lf 1925259)) (node (lf 2056419) (lf 8781650085962545086532) (lf 2056419) (lf 2056419))) (node (node (lf 221203) (lf 954855489308098600) (lf 221203) (lf 221203)) (node (lf 106114751783081) (lf 9297996768450533867548) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950537) (lf 107761669537806) (lf 16711950537) (lf 16711950537)) (lf 8523817057)) (node (node (lf 12684861595) (lf 1135009370007896122) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 8855446067257749012544) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321425) (lf 107762877497376) (lf 15101321425) (lf 15101321425)) (lf 3227941)) (node (node (lf 1335331) (lf 1117015862219309152) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 114358336749576) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507057873125) (lf 1441840) (lf 132507057873125) (lf 132507057873125)) (lf 3359079))) (node (node (node (lf 11208302727) (lf 963853892469833752) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 109963645616186) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756686) (lf 8781496932788888633356) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549861) (lf 129757271130206) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838725143) (lf 954870334929666092) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 9297969753449839362088) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 8191075029336124031002) (lf 14967070931) (lf 14967070931)) (lf 14167666968140198969408)) (node (node (lf 88521357615247) (lf 1080971125838446656) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 9372063005305799114848) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 108862389141536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183)) (node (node (lf 95119098552483) (lf 1117024658312331376) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 129755660517446) (lf 62129856929895) (lf 62129856929895)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 13087604776) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 116558702215196) (lf 11745435815) (lf 11745435815)) (node (lf 1035937878814244998) (lf 78074720927756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144046262788341934) (lf 8781541988576371720240) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 900812294652502148) (lf 878300893853155356) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221927) (lf 123159664394326) (lf 131403519221927) (lf 131403519221927)) (node (lf 2007253) (lf 87970459942926) (lf 2007253) (lf 2007253)) (lf 16846250171)) (node (node (lf 1269787) (lf 864790093830291508) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 7231916395095520575514) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 78074452492296) (lf 4362592303) (lf 4362592303)) (node (lf 1612349146651181094) (lf 7674638258362913259556) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3342661))) (node (node (node (lf 1597587) (lf 15033524320) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145800) (lf 109962437656616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 936859236700815496) (lf 7231844329804901122060) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057660081) (lf 8781650081564498575420) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 774704907278172292) (lf 954849991749959710) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255881) (lf 114358739402766) (lf 15101255881) (lf 15101255881)) (lf 140204578824415)) (node (node (lf 4093878299) (lf 1144013270727770164) (lf 4093878299) (lf 4093878299)) (node (lf 1414197357364871227) (lf 7084387492795500675124) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1144037465621479582) (lf 8191291202118238208026) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391773)) (node (node (lf 106113677910169) (lf 1144030862913814612) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 8781370829800298774536) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 8781541981979301953572) (lf 16040943843) (lf 16040943843)) (lf 3473751))) (node (node (node (lf 13221568645) (lf 756688309610414104) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 114358605185036) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 114362497499206) (lf 2007157) (lf 2007157))) (node (node (lf 115459056910483) (lf 1026913083346157608) (lf 115459056910483) (lf 115459056910483)) (node (lf 132503030833321) (lf 8855446047466539712540) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008923978503880856) (lf 108861181181966) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8523620417)) (node (node (lf 12684861581) (lf 900827140743299136) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860061) (lf 9150666030031676768320) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843361) (lf 129753110380576) (lf 1843361) (lf 1843361)) (lf 3424553)) (node (node (lf 124255955353763) (lf 1144037463741677664) (lf 124255955353763) (lf 124255955353763)) (node (lf 7121298999747529801888) (lf 130851011411976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307900350637) (lf 108864268189756) (lf 130307900350637) (lf 130307900350637)) (lf 3539303))) (node (node (node (lf 13355835527) (lf 1026927927625547800) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 138550948364346) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 108861046964236) (lf 15034097864) (lf 15034097864)) (lf 16443547829)) (node (node (lf 10671546515) (lf 1116987274916986924) (lf 10671546515) (lf 10671546515)) (node (lf 134153036562613) (lf 9298023796645367906344) (lf 134153036562613) (lf 134153036562613)) (node (lf 16980386011) (lf 6493992588950267789338) (lf 16980386011) (lf 16980386011)) (lf 3416479)) (node (node (lf 122606352326807) (lf 1135014321366990912) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 9372063014101892137072) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918533) (lf 122056528871456) (lf 64328745918533) (lf 64328745918533)) (lf 3522871)) (node (node (lf 125906229469349) (lf 1144046259834699888) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 8707745983091911983112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110620845065368920025317422) (lf 129756331606096) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 138548935098396) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 78074720927756) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946257) (lf 122057602613296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155211) (lf 954848892238331932) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540278906820018198) (lf 8781370833098833657870) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 68727732019261)) (node (node (lf 85232590957988797898440714) (lf 954870335466537012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639513) (lf 9298167914032467279916) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 96767358402586) (lf 69825364451359) (lf 69825364451359)) (lf 3178773)) (node (node (lf 53328528793625) (lf 963886881576763476) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 6051225685288554807304) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 7231970443788607258660) (lf 131407143297191) (lf 131407143297191)) (lf 3162443))) (node (node (node (lf 872488965) (lf 15436636262) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 139649252048936) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 87970325725196) (lf 647179) (lf 647179)) (node (lf 1085498367919390896) (lf 7674737355146901635140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593105863866925062) (lf 1026927928028200990) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695672361) (lf 9150359765465805717532) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430052505) (lf 130851414065166) (lf 14430052505) (lf 14430052505)) (lf 140204511576254)) (node (node (lf 33537319477261) (lf 900827140340645946) (lf 33537319477261) (lf 33537319477261)) (node (lf 137451571470490) (lf 9298023803242437673012) (lf 137451571470490) (lf 137451571470490)) (node (lf 6510338129) (lf 8707863086577828479002) (lf 6510338129) (lf 6510338129)) (lf 3211553)) (node (node (lf 123708011454621) (lf 1080981567642140758) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592305) (lf 7674584199774221926408) (lf 4362592305) (lf 4362592305)) (node (lf 62129722712165) (lf 8707863092075386617892) (lf 62129722712165) (lf 62129722712165)) (lf 3211615))) (node (node (node (lf 1105927) (lf 810731505138958360) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 130851279847436) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 129755660517446) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704687641) (lf 1134999474403246120) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827497320616) (lf 7822284265248361283614) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867118911640) (lf 8781650056275731136526) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8389533793)) (node (node (lf 52229017165851) (lf 963877535526600768) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 9372062987713613070400) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 8781442900588476366880) (lf 6913040483) (lf 6913040483)) (lf 3211569)) (node (node (lf 55528357437477) (lf 1117018061242564708) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194036617376) (lf 96766150443016) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104396091565) (lf 108864805060676) (lf 139104396091565) (lf 139104396091565)) (lf 3260781))) (node (node (node (lf 40134926082057) (lf 1116999920173121560) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 123158187999296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 8781650055176219508748) (lf 5839167571) (lf 5839167571)) (lf 206716307144760)) (node (node (lf 1253401) (lf 878300895061114926) (lf 1253401) (lf 1253401)) (node (lf 319511) (lf 9298275998224501112872) (lf 319511) (lf 319511)) (node (lf 16980386005) (lf 8191093043734633545754) (lf 16980386005) (lf 16980386005)) (lf 3211529)) (node (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 5903588682303826657288) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 8781713116566119088160) (lf 130307497681061) (lf 130307497681061)) (lf 3195197)) (node (node (lf 6641602578041397330052) (lf 1144052853146370172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 114358336749576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203907735787) (lf 130856782774366) (lf 140203907735787) (lf 140203907735787)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 10201686040) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 125354526933016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 8781650052977196253192) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485287) (lf 7674728336952530599984) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9740205152083657170948) (lf 711654512359882780) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637904994319) (lf 139650862661696) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043744303020015894674) (lf 84671925010446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147)) (node (node (lf 10805780631) (lf 963865987097739310) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 9371756731943835041836) (lf 1564839) (lf 1564839)) (node (lf 123159933780124) (lf 108861986488346) (lf 123159933780124) (lf 123159933780124)) (lf 3195149)) (node (node (lf 7010483411371519295630) (lf 1026930679290298440) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 5682236760618164142088) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705543946405) (lf 114360215797796) (lf 134705543946405) (lf 134705543946405)) (lf 3375425))) (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 123155906297886) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 7305604284502109274124) (lf 14027399367) (lf 14027399367)) (node (lf 7584194641) (lf 7305793462074738245692) (lf 7584194641) (lf 7584194641))) (node (node (lf 1206988890263601156) (lf 1116978478823964700) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 139654083887216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038103) (lf 8191093037137563779086) (lf 14967038103) (lf 14967038103)) (lf 16980549869)) (node (node (lf 8043618171440365453450) (lf 1026927929504596020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 9298276000423524368428) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 7674728324857902694426) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424537)) (node (node (lf 10625612834976808796184) (lf 1035944471856726100) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 8191047997842755108872) (lf 12953575599) (lf 12953575599)) (node (lf 1071983720075411622) (lf 8781496945983028166692) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 16912572540) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 109962706092076) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 8781587035567761784900) (lf 2056437) (lf 2056437))) (node (node (lf 95667109314694) (lf 810740301231980584) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318524526761) (lf 9297969746852769595420) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711852233) (lf 8781442890692871716878) (lf 16711852233) (lf 16711852233)) (lf 8523849825)) (node (node (lf 10805813403) (lf 1080966174479351866) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026781) (lf 8855301948771138011194) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 90170691190816) (lf 1843423) (lf 1843423)) (lf 3457315)) (node (node (lf 1008911880453079196) (lf 1035951068926492768) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96716463925156082222497824) (lf 103363220307976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788193594314407980) (lf 108863462883376) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 96766418878476) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114405) (lf 129756331606096) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 878300894926897196) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 8855211866882985787432) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 6936696432321592819738) (lf 1794259) (lf 1794259)) (lf 8120967233)) (node (node (lf 52228882882575) (lf 1035933476740448320) (lf 52228882882575) (lf 52228882882575)) (node (lf 95507501207548606221221916) (lf 8855464099248444571744) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 7674728328156437577760) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 1135033559263707238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 103363220307976) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598572) (lf 130855037943876) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 10604339230) (lf 286727) (lf 286727)) (node (lf 6912532515) (lf 98966515908636) (lf 6912532515) (lf 6912532515)) (node (lf 127008023060679) (lf 5682236762817187397644) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144046262788374758) (lf 8781532981377116962864) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 900812293645844612) (lf 783712106397941788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567662002214) (lf 139651399532616) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1745107) (lf 8707556835206096961550) (lf 1745107) (lf 1745107)) (lf 17114816747)) (node (node (lf 12416458905) (lf 1080971124630487086) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 8265006130714777223212) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 129752707727386) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 1080973874818842696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 6493893499862860808200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099004218327990436) (lf 130852890460196) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195205))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 94569274638376) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 8781343810401557757964) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107217) (lf 8781541995173441486908) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85771370446980) (lf 864777999202385950) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189365801) (lf 9371954879332323426328) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 103363622961166) (lf 14430150857) (lf 14430150857)) (lf 1139548161054703804)) (node (node (lf 18143888236557) (lf 1116991672963498036) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 8855301942174068244526) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 7674737332057157451802) (lf 140202699579551) (lf 140202699579551)) (lf 3277083)) (node (node (lf 10625756967207516209176) (lf 1117009265149542484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 7231844327605877866504) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 702645114081869848) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 128657491771530) (lf 103363488743436) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 954870334661230632) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 8265006121918684200988) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101141145) (lf 8707745986390446866446) (lf 15101141145) (lf 15101141145)) (lf 8523817025)) (node (node (lf 103914654638221) (lf 1144016569262653498) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 9150593972437638709312) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 114359947362336) (lf 15101321377) (lf 15101321377)) (lf 3309861)) (node (node (lf 1306097770557636643) (lf 1135030260728823904) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 106115557171361) (lf 122054918258696) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091627) (lf 129754184122416) (lf 139104396091627) (lf 139104396091627)) (lf 3408231))) (node (node (node (lf 13355786375) (lf 1008889888743620632) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 123157785346106) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756680) (lf 8191237151226128269324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980549845) (lf 130856782774366) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893331) (lf 1008900883859898412) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 7084387486198430908456) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 87971265249306) (lf 16846151899) (lf 16846151899)) (lf 3162371)) (node (node (lf 105014166282395) (lf 1116998270033264704) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021045) (lf 9372081019704308629600) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 8191291205416773091360) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 99517413499043) (lf 1135039056821846128) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 7674728314962298044424) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574827) (lf 130855172161606) (lf 69826572574827) (lf 69826572574827)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 11543863340) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 123155772080156) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 6493893502061884063756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 8191291214212866113584) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 106507) (lf 837755301926486044) (lf 106507) (lf 106507)) (node (lf 105015240155279) (lf 139652339056726) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 6936696425724523053070) (lf 16443416773) (lf 16443416773)) (lf 16846119099)) (node (node (lf 32437673631771) (lf 900818890849321012) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 7305703371390492999706) (lf 53332690001951) (lf 53332690001951)) (lf 3260687)) (node (node (lf 35736342749213) (lf 1144024265844047944) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 8707502788712033533960) (lf 4362592287) (lf 4362592287)) (node (lf 1612345298024710182) (lf 8191147092427720228900) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3162439))) (node (node (node (lf 1597603) (lf 15033983072) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 123156577386536) (lf 97318121824421) (lf 97318121824421)) (node (lf 647235) (lf 7305631306099873546252) (lf 647235) (lf 647235)) (node (lf 132507124990160) (lf 129754989428796) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 6641602571436743295004) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950551) (lf 122055320911886) (lf 16711950551) (lf 16711950551)) (lf 140203773386943)) (node (node (lf 33537051025421) (lf 1144021519816441908) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091610) (lf 8855274923874838855732) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1144037465621446814) (lf 114359544709146) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3440927)) (node (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 90169080578056) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 114360215797796) (lf 16846282987) (lf 16846282987)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 774702708119928856) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 117659421818926) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 122055186694156) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 8781587036667273412678) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704458259) (lf 1026927928699289640) (lf 5704458259) (lf 5704458259)) (node (lf 132504104607917) (lf 9371954881531346681884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227672) (lf 8781541969884674048014) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8389599345)) (node (node (lf 846764701413228684) (lf 954868683447631936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 9298239982621621616704) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101206689) (lf 130852622024736) (lf 15101206689) (lf 15101206689)) (lf 3457321)) (node (node (lf 1351717) (lf 1035953271707844708) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 7231916385199915925512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104127639725) (lf 1540156) (lf 139104127639725) (lf 139104127639725)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 1035911486507892760) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 139650460008506) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107839688) (lf 8707754992490189996044) (lf 16107839688) (lf 16107839688)) (lf 16443416757)) (node (node (lf 10671546503) (lf 1135001673426501676) (lf 10671546503) (lf 10671546503)) (node (lf 134152768102564) (lf 9371810772940340330536) (lf 134152768102564) (lf 134152768102564)) (node (lf 15101288605) (lf 6936714446720102334490) (lf 15101288605) (lf 15101288605)) (lf 3449251)) (node (node (lf 105014166282383) (lf 1144019867797536832) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 9372081028500401651824) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 8707863089876363362336) (lf 59930162274341) (lf 59930162274341)) (lf 3359035)) (node (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 7674737322161552801800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110621361578709332567638062) (lf 130855843250256) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 139648446742556) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 8781289767206029213708) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 8781650074967428808752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171595) (lf 954870333855924252) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 139653010145376) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540282755446259734) (lf 90169483231246) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 8389500989)) (node (node (lf 87421711769747) (lf 963869285632622644) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 9371954890327439704108) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8781442897289941483546) (lf 69825364418591) (lf 69825364418591)) (lf 3195157)) (node (node (lf 53330676293663) (lf 1008922874092453972) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 84671522357256) (lf 4228243487) (lf 4228243487)) (node (lf 130857387704518) (lf 7305757420083579682852) (lf 130857387704518) (lf 130857387704518)) (lf 3195211))) (node (node (node (lf 73733) (lf 16107266160) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 95669054717996) (lf 101716168319113) (lf 101716168319113)) (node (lf 745539) (lf 8781370831999322030092) (lf 745539) (lf 745539)) (node (lf 132507124760752) (lf 8191246189211708604484) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9961593105864873598986) (lf 1080971123556745246) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446953) (lf 9371720694350722990108) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711868569) (lf 7674638246268285353998) (lf 16711868569) (lf 16711868569)) (lf 140203706269886)) (node (node (lf 4093878285) (lf 954865384912748602) (lf 4093878285) (lf 4093878285)) (node (lf 137451705688218) (lf 8855446060660679245876) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332689952801) (lf 8781650062872800903194) (lf 53332689952801) (lf 53332689952801)) (lf 3277089)) (node (node (lf 123708011454617) (lf 1135024763170685014) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 8191093033839028895752) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129722662957) (lf 8781650068370359042084) (lf 62129722662957) (lf 62129722662957)) (lf 3277151))) (node (node (node (lf 1006706695) (lf 878300893584719896) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 105565196386356) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 6936768482219049484300) (lf 7449862223) (lf 7449862223)) (node (lf 8389566517) (lf 130855172161606) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687645) (lf 1135014319756378152) (lf 5704687645) (lf 5704687645)) (node (lf 1080961229026328744) (lf 8265006123018195828766) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (lf 8389533761)) (node (node (lf 18144022421519) (lf 1008911878976176192) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311917) (lf 9372081002112122585152) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778806307) (lf 8191201133424225517600) (lf 6778806307) (lf 6778806307)) (lf 3244337)) (node (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 869298094524989600) (lf 8707655911099364409352) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139104127590573) (lf 114362363281476) (lf 139104127590573) (lf 139104127590573)) (lf 3309933))) (node (node (node (lf 9740061028098481635332) (lf 1134990678310223896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 126456722931776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107619411) (lf 129751768203276) (lf 6107619411) (lf 6107619411)) (lf 16712114361)) (node (node (lf 2214797321) (lf 900815592314437678) (lf 2214797321) (lf 2214797321)) (node (lf 1396149973103722518) (lf 9372080988917983051816) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101239453) (lf 8707601877799440515098) (lf 15101239453) (lf 15101239453)) (lf 3227913)) (node (node (lf 105014032031887) (lf 963880280748900424) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 76974940848136) (lf 139101174472861) (lf 139101174472861)) (node (lf 125909316706469) (lf 96768029491236) (lf 125909316706469) (lf 125909316706469)) (lf 3277117)) (node (node (lf 8412526040113757855906) (lf 1144052856904466556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 8707800026287440527368) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507192090799) (lf 1933420) (lf 132507192090799) (lf 132507192090799)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (node (lf 2751782947) (lf 138548666662936) (lf 2751782947) (lf 2751782947)) (node (lf 56630687948871) (lf 129751499767816) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411994799) (lf 8191237171017337569328) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 110512261111941) (lf 756690508633669660) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060943) (lf 123158724870216) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 6493947546356924235790) (lf 1744981) (lf 1744981)) (lf 16980599019)) (node (node (lf 10268893321) (lf 1026927929101942830) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 7084387488397454164012) (lf 1564823) (lf 1564823)) (node (lf 138553499271324) (lf 114359544709146) (lf 138553499271324) (lf 138553499271324)) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 1035937874786959432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7084401006900703232156) (lf 5903597689503081414664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820260036) (lf 122056797306916) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440961))) (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 125354929586206) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 7674539165976971395084) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194609) (lf 107764756545596) (lf 7584194609) (lf 7584194609))) (node (node (lf 1206988891270258698) (lf 1116999920441557020) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 138555109113976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 90169483231246) (lf 14430036119) (lf 14430036119)) (lf 139104664527037)) (node (node (lf 8043618172539877081226) (lf 1035926879670681652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 9372062976718496792620) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 8191237158922709663770) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 10625756950164884652056) (lf 1035944475614822484) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 84671522357256) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 123156845821996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 7305649320498383061004) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 122058944790596) (lf 2007267) (lf 2007267))) (node (node (lf 95668115988618) (lf 864783496760524840) (lf 95668115988618) (lf 95668115988618)) (node (lf 106114751783085) (lf 9371756723147742019612) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 103363622961166) (lf 14295834777) (lf 14295834777)) (lf 8523849793)) (node (node (lf 103914386186381) (lf 1080971125435793466) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321425) (lf 6936714450018637217824) (lf 15101321425) (lf 15101321425)) (lf 3522851)) (node (node (lf 1008911880453079192) (lf 1080987065200279648) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 107761266884616) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788191944845590572) (lf 114361021104176) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375461))) (node (node (node (lf 9597689991) (lf 954846693215076376) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 139650057355316) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513262256791076936) (lf 7231970430594467725324) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114389) (lf 130855843250256) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910023) (lf 864785695783780396) (lf 1677910023) (lf 1677910023)) (node (lf 4094074917) (lf 8264925063722461151272) (lf 4094074917) (lf 4094074917)) (node (lf 2056411) (lf 7231844337501482516506) (lf 2056411) (lf 2056411)) (lf 7584096321)) (node (node (lf 86441664369572614550798358) (lf 1035935129564659776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919622172) (lf 9150666047623862812768) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 8191237162221244547104) (lf 15772475619) (lf 15772475619)) (lf 3473717)) (node (node (lf 88255274414894044026257412) (lf 1144040758518464614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8707709954294892953608) (lf 1728707) (lf 1728707)) (node (lf 1135039063399366828) (lf 122059079008326) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 13087522846) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 105563585773596) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575462789314) (lf 5903597691702104670220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080995317913796782) (lf 8191246178216592326704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379454317793297612932) (lf 878297595318222876) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 131955623329876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 8781343811501069385742) (lf 14295916741) (lf 14295916741)) (lf 17114816731)) (node (node (lf 12416393353) (lf 1144021519413788718) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 8855301941074556616748) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034775) (lf 130852219371546) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 1117002671837872200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 7231763262812585050120) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 7231916400593078714404) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227973))) (node (node (node (lf 1597579) (lf 14228676692) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 95668786282536) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 87970325725196) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107185) (lf 114361826410556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 94567463469188) (lf 900806796221415454) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416622125) (lf 9372026936926361485336) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 107761669537806) (lf 16711868629) (lf 16711868629)) (lf 2089087)) (node (node (lf 33537319477275) (lf 1135006071473012788) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 9298239972726016966702) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 108861986488346) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293467)) (node (node (lf 106113677910173) (lf 1135023663659057236) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 7674566185375712411656) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 108862657576996) (lf 15906726115) (lf 15906726115)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 878287699444989976) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 107761535320076) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 130855037943876) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1008898684836642856) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 8855301932278463594524) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950489) (lf 7674737325460087685134) (lf 16711950489) (lf 16711950489)) (lf 8523751521)) (node (node (lf 10805813389) (lf 1144021520219095098) (lf 10805813389) (lf 10805813389)) (node (lf 33539064438813) (lf 9298167925027583557696) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025113761) (lf 122056528871456) (lf 123710025113761) (lf 123710025113761)) (lf 3375401)) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 1114120) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057873069) (lf 130853695766576) (lf 132507057873069) (lf 132507057873069)) (lf 3424615))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 131953878499386) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 107761535320076) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549813) (lf 130857722298476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671562903) (lf 1026915282369413164) (lf 10671562903) (lf 10671562903)) (node (lf 103366442524836) (lf 8265006128515753967656) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967070875) (lf 8781370839695903424538) (lf 14967070875) (lf 14967070875)) (lf 3195139)) (node (node (lf 122606352326811) (lf 1116999922857476160) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399599773) (lf 9372026978707803340900) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520133) (lf 114359947362336) (lf 59930162520133) (lf 59930162520133)) (lf 3473719)) (node (node (lf 95119098552453) (lf 1135039060579942512) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910847266882) (lf 8191237149027105013768) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856897071) (lf 122059750096976) (lf 62129856897071) (lf 62129856897071)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087637548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 131951865233436) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 6936615359831718608908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385))) (node (node (lf 122891) (lf 864776899690758172) (lf 122891) (lf 122891)) (node (lf 131404458762415) (lf 131956428636256) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 7231844330904412749838) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 85232590831888008332066826) (lf 900827139937992756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825541145) (lf 8412724198492798189612) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 7674638252865355120666) (lf 69825498701855) (lf 69825498701855)) (lf 3293455)) (node (node (lf 53328528793629) (lf 1144024269602144328) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523358271) (lf 8781289765007005958152) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 8707655926492527198244) (lf 131407143526599) (lf 131407143526599)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 15301959780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 125355600674856) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 7674566187574735667212) (lf 745551) (lf 745551)) (node (lf 132507124990128) (lf 130854501072956) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9961448981879698046982) (lf 1008893187278503966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101255833) (lf 1163278) (lf 15101255833) (lf 15101255833)) (lf 140204511707358)) (node (node (lf 2214830093) (lf 864793392365174842) (lf 2214830093) (lf 2214830093)) (node (lf 104466222637210) (lf 9297996781644673400884) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144036915530088606) (lf 8781587012478017601562) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3490079)) (node (node (lf 106113677893785) (lf 1008923973604081750) (lf 106113677893785) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 6936714436824497684488) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1126030764565946594) (lf 8781587017975575740452) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3539287))) (node (node (node (lf 13221601413) (lf 783709907374686232) (lf 13221601413) (lf 13221601413)) (node (lf 59927477755949) (lf 123156980039726) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 1146892) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 122059079008326) (lf 8121131093) (lf 8121131093))) (node (node (lf 3557007385) (lf 1080956278874701864) (lf 3557007385) (lf 3557007385)) (node (lf 132504104607913) (lf 9372026939125384740892) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 114358739402766) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8389599329)) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 9372026958916594040896) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101206689) (lf 7674638256163890004000) (lf 15101206689) (lf 15101206689)) (lf 3440943)) (node (node (lf 55528088969251) (lf 1080989264223535204) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118368) (lf 7674638242969750470664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139104396091621) (lf 129754989428796) (lf 139104396091621) (lf 139104396091621)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1080947482781679640) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580074636) (lf 109964048269376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16107962577) (lf 114358605185036) (lf 16107962577) (lf 16107962577)) (lf 9298276040562678857908)) (node (node (lf 14429708439) (lf 1144008872681259052) (lf 14429708439) (lf 14429708439)) (node (lf 134153036538020) (lf 9298167911833444024360) (lf 134153036538020) (lf 134153036538020)) (node (lf 14698586269) (lf 7231862351899992031258) (lf 14698586269) (lf 14698586269)) (lf 3383707)) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 9372081032898448162936) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418382426148) (lf 129753110380576) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440955)) (node (node (lf 125906229502117) (lf 1144050654123114616) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 108860778528776) (lf 125908377215173) (lf 125908377215173)) (node (lf 110621361578709332299202606) (lf 1818718) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 95668115193886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 5903651734897633214476) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211025) (lf 129754184122416) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 131956697071716) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 6493992582353198022670) (lf 14967038163) (lf 14967038163)) (lf 16980599021)) (node (node (lf 102815008792731) (lf 1008905281906409524) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 9150666019036560490540) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 103364428267546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227925)) (node (node (lf 35736342732825) (lf 1008922877850550356) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 6493947543058389352456) (lf 8523341871) (lf 8523341871)) (node (lf 130857387704486) (lf 7674692301558441803812) (lf 130857387704486) (lf 130857387704486)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 16107724912) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 98967589650476) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 90169349013516) (lf 876635) (lf 876635)) (node (lf 132506990543024) (lf 108864805060676) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 81605370723245044522893318) (lf 1116979578335592478) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124826914795126824) (lf 8855220867485170778140) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101239497) (lf 8191147080333092323342) (lf 15101239497) (lf 15101239497)) (lf 1148555359906676926)) (node (node (lf 10478020867438799962124) (lf 963872584167505978) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548349) (lf 9371954894725486215220) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 129752707727386) (lf 6510338081) (lf 6510338081)) (lf 3293473)) (node (node (lf 864779649745649816) (lf 1144031962425442390) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362575921) (lf 90169080578056) (lf 4362575921) (lf 4362575921)) (node (lf 68726792429613) (lf 129753378816036) (lf 68726792429613) (lf 68726792429613)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 837753102903230488) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 7231916387398939181068) (lf 6375989263) (lf 6375989263)) (node (lf 7852564565) (lf 8781713137456840015942) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182836931263069306884) (lf 1144006673658003496) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1080969475564880044) (lf 8412580075608140677150) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376087579) (lf 130851414065166) (lf 6376087579) (lf 6376087579)) (lf 8389402689)) (node (node (lf 34636831121423) (lf 1008913531800387648) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 9150666034429723279432) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181492323) (lf 103364830920736) (lf 7181492323) (lf 7181492323)) (lf 3260721)) (node (node (lf 55528894341157) (lf 1144039659006836836) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 8781442887394336833544) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 122058944790596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342701))) (node (node (node (lf 9740205143286557491204) (lf 1135014318682636312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 131954281152576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 130851279847436) (lf 14430150867) (lf 14430150867)) (lf 16712106168)) (node (node (lf 3825410057) (lf 900827139535339566) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 6862999537914772619308) (lf 1564857) (lf 1564857)) (node (lf 16980385949) (lf 96767358402586) (lf 16980385949) (lf 16980385949)) (lf 3260681)) (node (node (lf 122606218076303) (lf 963880284506996808) (lf 122606218076303) (lf 122606218076303)) (node (lf 103915996946589) (lf 8190984947447971807240) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079493) (lf 103365099356196) (lf 134706081079493) (lf 134706081079493)) (lf 3309885)) (node (node (lf 8412490009117514285188) (lf 85772107743256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 8781587002582412951560) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735783) (lf 1949806) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 10470121500) (lf 90119) (lf 90119)) (node (lf 3154452519) (lf 86871887822876) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 130851011411976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485231) (lf 107763951239216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 756688309476966532) (lf 774704907143184412) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 125357748158536) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933445) (lf 7231817309306648477710) (lf 5704933445) (lf 5704933445)) (lf 16980599003)) (node (node (lf 101715631349897) (lf 1035923581135798318) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 9297996777246626889772) (lf 1368215) (lf 1368215)) (node (lf 138553096568988) (lf 122056126218266) (lf 138553096568988) (lf 138553096568988)) (lf 3260685)) (node (node (lf 8191210140627843104918) (lf 1035937878545055816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 6051171642093026263048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820260004) (lf 1343524) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567))) (node (node (node (lf 1597575) (lf 13422911560) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 131951999451166) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 8191048000041778364428) (lf 13490512009) (lf 13490512009)) (node (lf 62129722499121) (lf 8781532987974186729532) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652997285959254020) (lf 1144000076588236828) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 139654620758136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 8707601871202370748430) (lf 122609976533143) (lf 122609976533143)) (lf 16980549821)) (node (node (lf 1286173) (lf 1080962875944468532) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 9372080991117006307372) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 107762474844186) (lf 140202833862815) (lf 140202833862815)) (lf 3195163)) (node (node (lf 10625756967207516225564) (lf 1080980468130512980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 6051252706886319079432) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939)) (lf 3260753))) (node (node (node (lf 303109) (lf 17046790270) (lf 303109) (lf 303109)) (node (lf 828759099802173576) (lf 125355869110316) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794187) (lf 90169349013516) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 8707863109667572662340) (lf 2007251) (lf 2007251))) (node (node (lf 783713206178758790) (lf 900827139132686376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849709) (lf 7084387479601361141788) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711852185) (lf 8191237152325639897102) (lf 16711852185) (lf 16711852185)) (lf 8523817073)) (node (node (lf 10537361549) (lf 1116994971498381370) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504365) (lf 8855337980866691924032) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321377) (lf 103364830920736) (lf 15101321377) (lf 15101321377)) (lf 3195173)) (node (node (lf 1008911880453062808) (lf 1080987068958376032) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691323553) (lf 108860778528776) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314358828) (lf 122057602613296) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391845))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 105565599039546) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271052884099144) (lf 103363488743436) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712114357) (lf 8781713142954398154832) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 878307491996762156) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136868) (lf 7084360464600666636328) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794203) (lf 7305631313796454940698) (lf 1794203) (lf 1794203)) (lf 14167666970339222224960)) (node (node (lf 88521357615255) (lf 1080969473014235200) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 9372026976508780085344) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 107762877497376) (lf 15504007331) (lf 15504007331)) (lf 3359031)) (node (node (lf 88255274414894044227608580) (lf 1144040762276560998) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 8781496930589865377800) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 1622086) (lf 1957999) (lf 1957999)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 11275427880) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 109961632350236) (lf 11342766243) (lf 11342766243)) (node (lf 963880284776317062) (lf 6051171644292049518604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144046262788374702) (lf 108863462883376) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 900812294652502150) (lf 810733704162213916) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524477583) (lf 138552693194836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1745093) (lf 6051252710184853962766) (lf 1745093) (lf 1745093)) (lf 17114816699)) (node (node (lf 828750302635278472) (lf 837768496066019380) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 9150449846254446313516) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701915) (lf 6936768489915630878746) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 1318945) (lf 1135017066589290568) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 8190993954647226564616) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 105564391079976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 6936696424625011425292) (lf 14027399305) (lf 14027399305)) (node (lf 132507191877809) (lf 122058407919676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126730) (lf 900827138461597726) (lf 94568470126730) (lf 94568470126730)) (node (lf 62125695688749) (lf 8412426952121298173980) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150809) (lf 108861181181966) (lf 14430150809) (lf 14430150809)) (lf 8523735135)) (node (node (lf 1946378253) (lf 1135014320561684532) (lf 1946378253) (lf 1946378253)) (node (lf 34638710399003) (lf 9372026949020989390894) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008928926708973726) (lf 8781541976481743814682) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326235)) (node (node (lf 123705863954589) (lf 1135023667417153620) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 87970057289736) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 8707755005684329529380) (lf 16846266603) (lf 16846266603)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 711652313336627224) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 108861046964236) (lf 6376005711) (lf 6376005711)) (node (lf 137455329886418) (lf 8191291226307494019142) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14161240211) (lf 1008913530189774888) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 9298023790048298139676) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711753881) (lf 8191246159524894654478) (lf 16711753881) (lf 16711753881)) (lf 8523751489)) (node (node (lf 12684894365) (lf 900825487919087680) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860077) (lf 9371954901322555981888) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843409) (lf 1310752) (lf 1843409) (lf 1843409)) (lf 3408169)) (node (node (lf 15235063971) (lf 1144037459983581280) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 129751499767816) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639781) (lf 107764756545596) (lf 139104127639781) (lf 139104127639781)) (lf 3457383))) (node (node (node (lf 11208351879) (lf 1026904287253135384) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 136351925076026) (lf 130304812884133) (lf 130304812884133)) (node (lf 131956429430984) (lf 7674737324360576057356) (lf 131956429430984) (lf 131956429430984)) (lf 16443547861)) (node (node (lf 10268893319) (lf 1080958477897957420) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925860) (lf 9150449844055423057960) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569883) (lf 90170288537626) (lf 14698569883) (lf 14698569883)) (lf 3252619)) (node (node (lf 88521357582479) (lf 1135012668542779456) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 9298276037806919712880) (lf 139100906021037) (lf 139100906021037)) (node (lf 55531981545509) (lf 8781587015776552484896) (lf 55531981545509) (lf 55531981545509)) (lf 3506487)) (node (node (lf 125905692598437) (lf 1144046256076603504) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868501719538221060) (lf 107761266884616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 110621361578709332567834702) (lf 1704016) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 11678081070) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 136349911810076) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8190993956846249820172) (lf 1646665) (lf 1646665)) (node (lf 7584211053) (lf 8781587024572645507120) (lf 7584211053) (lf 7584211053))) (node (node (lf 221195) (lf 878307490923020316) (lf 221195) (lf 221195)) (node (lf 131403519221903) (lf 136354475212896) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540282755446358038) (lf 87970459942926) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2072701)) (node (node (lf 85232590957989897477251082) (lf 954862086377865268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639529) (lf 8855446056262632734764) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 8191147086930162090010) (lf 69825364451415) (lf 69825364451415)) (lf 3326223)) (node (node (lf 35736342749209) (lf 963886877818667092) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 5903651732698609958920) (lf 4228341807) (lf 4228341807)) (node (lf 127008828350631) (lf 8781442902787499622436) (lf 127008828350631) (lf 127008828350631)) (lf 3227975))) (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 8191075021639542636556) (lf 876623) (lf 876623)) (node (lf 1085498367919390896) (lf 8781713131959281877052) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593097067773902854) (lf 1026907585788018718) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868617) (lf 129751902421006) (lf 16711868617) (lf 16711868617)) (lf 140204511707326)) (node (node (lf 4093911069) (lf 900822189384204346) (lf 4093911069) (lf 4093911069)) (node (lf 137451705696443) (lf 8855301945472603127860) (lf 137451705696443) (lf 137451705696443)) (node (lf 1843297) (lf 122056126218266) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 123705863938201) (lf 1026938375871692886) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 7231862342004387381256) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 122056797306916) (lf 1941613) (lf 1941613)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 131953073193006) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 129751768203276) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 8781650087062056714310) (lf 8121131061) (lf 8121131061))) (node (node (lf 5704491033) (lf 1080971124227833896) (lf 5704491033) (lf 5704491033)) (node (lf 864788446912544936) (lf 7379562407478526738462) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253129368) (lf 122055320911886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8389599297)) (node (node (lf 18144022454287) (lf 963875882702389312) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 9298276011418640646208) (lf 68723839311925) (lf 68723839311925)) (node (lf 1859683) (lf 96767761055776) (lf 1859683) (lf 1859683)) (lf 3178801)) (node (node (lf 29140078370853) (lf 1080989267981631588) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305052832) (lf 8191147077034557440008) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132507057823917) (lf 130854501072956) (lf 132507057823917) (lf 132507057823917)) (lf 3244397))) (node (node (node (lf 1122313) (lf 1080971123154092056) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 117660629778496) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131956429430984) (lf 122055186694156) (lf 131956429430984) (lf 131956429430984)) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 810743599766863918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 9371954888128416448552) (lf 516119) (lf 516119)) (node (lf 16980336797) (lf 7674584209669826576410) (lf 16980336797) (lf 16980336797)) (lf 3178761)) (node (node (lf 122608365609119) (lf 954873081494143048) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557073053) (lf 5239505895649074839560) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681093) (lf 130852622024736) (lf 130307497681093) (lf 130307497681093)) (lf 3506491)) (node (node (lf 125905692565637) (lf 1144050657881211000) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 8191291192222633558024) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192090855) (lf 129757271130206) (lf 132507192090855) (lf 132507192090855)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 6493947545257412608012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210993) (lf 130853695766576) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 136355548954736) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134471) (lf 6936714440123032567822) (lf 14430134471) (lf 14430134471)) (lf 139105067180221)) (node (node (lf 8043492070650799079562) (lf 1008913530995081268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 9298239971626505338924) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8707709964190497603610) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293461)) (node (node (lf 53328528777241) (lf 1026937272601968724) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 7231817306008113594376) (lf 8523341855) (lf 8523341855)) (node (lf 127008761233574) (lf 103365099356196) (lf 127008761233574) (lf 127008761233574)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 16644137080) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 102266124582956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063621130) (lf 6493992581253686394892) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 811091) (lf 8781541999571487998020) (lf 811091) (lf 811091))) (node (node (lf 96217938911367) (lf 1144001176099864606) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 6862999529118679597084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711950549) (lf 96766553096206) (lf 16711950549) (lf 16711950549)) (lf 8523849849)) (node (node (lf 88521223397517) (lf 1008908580441292858) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 9150666023434607001652) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510223393) (lf 130852219371546) (lf 6510223393) (lf 6510223393)) (lf 3326241)) (node (node (lf 1008894837821505688) (lf 1026943869671735392) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362575905) (lf 8781388844198808289288) (lf 4362575905) (lf 4362575905)) (node (lf 13429788193594314408036) (lf 103365904662576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342687))) (node (node (node (lf 1543626759) (lf 864774700667502616) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 125356405981236) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 7674638245168773726220) (lf 7449731087) (lf 7449731087)) (node (lf 7852433461) (lf 122059750096976) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981046451145162756) (lf 878297596391964716) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1080969475564880040) (lf 9371954882630858309662) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107586587) (lf 8781713106670514438158) (lf 6107586587) (lf 6107586587)) (lf 8121098337)) (node (node (lf 52229017165839) (lf 1026926277485690944) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 9372026963314640552008) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913024035) (lf 8707709967489032486944) (lf 6913024035) (lf 6913024035)) (lf 3309873)) (node (node (lf 88253503491431971867082756) (lf 1144039662764933220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 7231970428395444469768) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 1605700) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 1143997877564981272) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8781713105571002810380) (lf 14295916691) (lf 14295916691)) (lf 2056315)) (node (node (lf 10330428900450345598984) (lf 954858787842981934) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515687) (lf 7084360466799689891884) (lf 1515687) (lf 1515687)) (node (lf 16980287645) (lf 103364428267546) (lf 16980287645) (lf 16980287645)) (lf 3326217)) (node (node (lf 122606218043535) (lf 1008916277022687304) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 76974940848136) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 107763145932836) (lf 134706081079461) (lf 134706081079461)) (lf 3326269)) (node (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 122054918258696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192058031) (lf 7231970450385677025328) (lf 132507192058031) (lf 132507192058031)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1254407802d0056008400c808d081e0e5425f885501ce21a403c8873116e258c48381ff11fe257a45bc079004200b4207830105fe0bf4223809d0136240c47d852d031a22dc48389c30da22792483c5610b3d22de171802b003207fc04e809b17222e945ff8bbd02c2076c45b4903805a006423789030dca270c5fa8bf90b3e10642b083fd17dd240e171802b003227842cf856103fe275447fc1db177923ee17f82fd061e027445489c303421b7407f89e30e421a0c37a833b0d6e1d9c4a08601071e3c4448348a98bfa1682439c40317e921a6187809d129e25fc36e86e50da206844c7898913261a0c19d86b7126e17f4300838f067e261447d820905620bec5b883c290ab1254010802d081e217c43d886b10c21b94368887510fe1a0c35b85fd10e6100c7778bf4872b0bdc24a832d064e203c268839510051c8e3fe8762872b00b424a8021081e0bfc17e830f01ce03644bb895300f20c2c2ab80ff0e421bd43b382fb072a0e3c1c989b1127622c4293858d8d1e1ae22abc30105fa027404d818f032e060c458430b8412081c4d188ff0b423c2c30489a70d9e26c217cc6f50ece0bea17bcf130cfa0cb419082f7097e12cc17c42f79e2619f4190832d05ee130c25b82f9932e1c8c48d42f79e2619f42c682f905ee0c84196832706160bf44078557095a246c4ab8869136a25ec49e86dd0dca1b440d08079067e26ec4dc89bd0d061adc300890305620f0c11887850fe61d422abc67d06420cb42ab891d1336036443545578cfa0cb42688321064e0c0417e809d01363c642ab891110b21b4407189311dea22a22abc67d065a0c9c2ab87838cbe254a2abc67d05f20bdc18082fd013a026c368855701c603644588ef51361155e36886e5065a0c2c17e809d1e1e21d443f868306761adc35c885d0bce180424e852b10aa193c427833f0562155c0cd83c30b221e0c3e4c7ff0f913c6643d8f1701b226b64d686dd12a53c5e49686dd12213c4e22386610cca199c7898f1712353c4e3328661088e3c4c78bc4b30a013c56432899f12ee076c03c8bbc90df03644374f138cca198422385010cca265c266872381b221a22c6c80f05fa0c2c193832d1e26163426184ad097e25ec4ab8869127a26d403c838f067e1b9436e86d1034226e44dd89bd01fe1a0c39186b70de618043c28f15120516364078f13065a0c9c18582fd013a1634432899712a612dc2598977133601e437286dd0da206844d389ad136203fc341872306761adc379893b0c021e141c7833f11fe3c5615883c29e270c84196832706160bf404e88591222246c25b84b31226247403c86e50dba1b440d08927125a24c407f86830e420cec35b86f5121e18043b3838f11ee3c4610382fa8b1b203c2c680d91e1f0cb419382fd10be21cc43484b30ec321ac43d86e50da221d443f86830bfa1ada2c6c32d064e0bf404e82090ec21634787893d85fa027449e833b0d1e1a244de86c513753c3e25980d910ba21ec344833a8ec30cb4193865f81b2217a2c6c65f065a19ec193830b005a00641c7833f05f61d9c37a876105ce03640e981d703b621a4429886f096e12cc1fd887b0bb61632786c2fb1d261c82785c21b0bfe1682784c6610cf93b0e1d386831d861ae245fc09d114e22fc47a894b02260d3467f4f0780520084251817101ed3c16341864e9d87111c04e809b005a00ac01080190a5e3b0c0d881829e0719c41794f018f060f0a77fc29106113bf60c1852e9df73bec37286d912dd3bee4ad86db139527264b586e513913be610e83089def1b744e24bb7977210645db4ef58a560632779c68f0c9d23b647681d903ae2482476c8ed03b62382778c95f03b2239243dc86b10f61b7442f4eef80f2200a776c099189335ec6e5825d18913bae12f8dbe9dd307641174ee78f921ffc3a64ee58ffe1eb2151c6830d6d0a86150830305452bae273811e95cf05ac0b3830895632ac4573834915d53b8e34483389dc319242c34edf85f62dc674987828b1308642b3859c87b71624322858c87af0f6c17e83d695df2bcc57686c915dd2dbe5a78b670dc22da25a8cb5116de1b145b84edd829a01540554edb874e1ae276cc0531d653b5e250840e815b0264138805301593b563eb878d8fda1e32769c323048e3b4618183d29d9f01541fe441187c61042766c09900aa02b2765c9f513921b444b54ec986460ca40e24ec784c602b2762c2150b41090e12182ff04913b0e07680eb0a5e111c01a4ec18136030a75fc21b1d7b15842ce4ebb8086093c0518eb9857a3ade38187fb0eb13ad604d80c10186022c04480f5075e0ca473c4eb3813202b2758c1270a0d1bbe05187050dde1e341f84eaf87ba15cc1f84ead87ba15cc02583f09d5716ac2254ea98c6211d2753c78f0e971ef43a54ea589d2193a751c2851d353a86276844a9cff010c73f80a38126028a74fc04b0452106c74ec05d00fd3a6e04a80b89d331ff43f547938ff21e4a74bc61b0b813a5617d87611d271ffc3b34e918472022a747c0fb03493a3603180b89d170ecc3418e7a9d131c04743c7f90e19040608083089d0b1fe43924e838e4e1fec3874e818fb61ef43844e7f83c61c143a4c7ed0e9139f623c84969cf7149c35c4e79842a0c222d1c21b0b4539de2f6820d051539d610a859c9ce715642ba4e7180e61052737c5590b21) (ReplayFast.packedGroup 6 0xa82462c02b0042235446e86b90d6e3c1c2fe86011df10dfe015801906fe092c46288a903f21b6448d86df0daa1b2447688d91186235446e84ff121e1a0c44286ab124a17540ee88d091db092c015801903f223fc476890f1af923fe49688fe8db3027436c490f813a13fc7718921121e223a496c09d125a27e41a383a7066a2522487c34d121d23b612581d711da249c49e8930924b027404c8cf3025e310248dc8cd10d624fc48e834711fe035427f889c918b027445b84ff1dc60704462895b12361b8436589c5139e1a0c1d986ab0c5a1ada462c09d1dc6092c01580190dbe1b243718973118a259c49a88950d060d3435585d503fa3bc46cf491b813a0264466895b113a24fc15b83411a1e04bc62d437f86fe20c2479c2310f0b19e43a987e90fe90dfe22386df0daa1b2444388a906fe049c282878510262386169883a8f0b1d4434186ab0f0a214e04c802b003209d42ed81fe8ea302644f7885311e90dfe1bf875091530c6c1784887924a22a23a8c0990ea213fc450888710a7176413d4751813200ac00c88f313d609d413d85d703fd0dfe4a084ff11e60b4c4f5436b888e027404c836b02a614141bf875112361b7c49283d711c2214c06a894191420b4c443485390a60b4c43a48e191c20b4c493491b813a02640a9891a8ea30274771809902a6026c17882fd06020c6c0c1892510d6227449f895b116a06741a18750924b1b7c36486e312e623944b386830bb21aaa1bfc09d088e02640a985051dc6026c015801904960dfc17a82f103fa0bf4180831b0306249436f86c90dc625cc4b3893d8d0624de2ea86aa924b0274435889d127e256c45a8359033a1d460898ce286ff0274223809902a6141448d824b005600640fc809d1dc602640a986df0d921b8c1bf8937124a1d4249bc6831262248447d492587ae0274771809902a61aac48981d71a8614fc4908cf31b3a04a431888a092430d7c1a388929227249c498862d074e1ada1bfc09d0132054c428837f11090dae43d84ff0d421aa41b58851119a221437188c506ea0dfe06a88c286d70dac1bf89131237247443580d51139244e371875106f221ce443878590a6035447047519222217c06a889486ff0dd41bf86f391ca1b8c475436b862e0cf4224802d0056092c489837506d621cc435893f12b6227437086cb033a0e3c15b89c5139e0f0c3c2864f0de61d4448d82f305fa1adc2fe83db0ad1246e18b802b0032074c0fe8561138608241174873813a0264371885f112a067c439491384960cf4015801903f2244c48bc8fb1239244e04c88fb10b2223c0cf89039a86354412e8c2c90f70cf42238505116e0ddc43d890306e623fa481c8cd0daa236247fc8fb123a1b5449648fb862e195c0eb87f18cf20b9c39187f0916f22a44e586d712b522a636a86e312dd21ee47586d511e506261d98182830b0614182818890e733ac0978c3890df0694434c7030ff61ce2268c3b309a12186223809d0132054c1c085008e43153c28146d987420cd2268c09d013603d477a42f785ee20fa185c08708610bde407802d0042006417b849506160e5426884c3098e199425f840f12262164046867d123a01e417f832710e6244449286e50da2168449385fd126113461ca830b05ee12544078447013a026c390891d09a2198c33e82fd06020c9c4888f170dca1b4449389310baa1a0c35586b90aae3bf2268c395123a245c24a802d0052111c24184490056248426884cf10b2039c36c867d05fa0c9c4888f170dca1b4449389310d06193c35b85fd0ad11b6632186611e2e24b436c86c3124e24c41d386b70d72179c2fe850b124a215673e82091cde1f3e3d887838fd21f3a268c44709a20cb433e86610a011c861ca8917092a00b40108019099a1324046840f07f62164489807910e624943b0872112411d86331890705fe19f2390c3eb17dd0e5633383210cf90c2e407802d0056008400c82e3061619f4331866507fe07fc1ca84cd0992023478a886f03b61c8406c8860872b0c2c33e86610cca0e52390c3eb1b550e56223850086170bdc193867b065a0e5426484c306161e0c24a830105fa1c8445b830105fa125437286d10ec203644d389b10bfa23fa3b0c6d10ec203644d6868313611d860168021082a1b44014844709061124015864f0ad21d8429786b910d11d8636e8077013a026c0c188430aae1aac2bb85d508ea10c22abc4470aad1c860168029088e120c224809d013600ac43d886b0ec21c82185c2f7092a00b40148447072a130c24184c9065a19ec193830105fa203c224809d013600ac0108855082a1e0c185887b10d61c8637286d110ea21fc341864f0d7215a429785d503061aac2abc14f0a050c2e17f82fd061e027407380d913360c2c2ab89ad0da203fc4d887210d061bd419d876712760e3c17d4855872a130c264832d0cf60c9c17f82fd101e0b8c17b890310aa109c3c18761123622a447d491b916e1b9406c89a6920700ac00c89070ac210842c5858503f2176c2eb8efb13d63bdc4b34855892a00b401484470906006417182fd005607fc3c188550ec223ec47f85950bfa193c3418efb1dee27aa47fc2ff05fa1adc324859c91f721a436888b781b2266a434c0d91361215617f885510d61b943688875115221fa42ac8ff01b2267a1cac32d064e0bfc17e82e305ee)) (q (ReplayFast.packedGroup 6 0xb3c100885290eb06dc257885106460bdc015801913d20dac1d383d3059e214c43a820090a321444e289e90dc6259a428c9c910a21b7c4ad4853895e0bdc04e8ee310a621d441f8861836e1124223836b10a21b7c341886112b521d60db8449088e27144f486e306d6259c34188618a060c8c1d386b707a60f5416481b50c1a136426982150816241a429c8610892177c4a3892b13b223c442989e890c3218436f89271286275447781dd068e35f2430c4490bbe24fc48e89c5137e23ac429c1dd068e16ec6d048518dc21b8c4e247518cd224da379c30305fa091a257c4af036e155c41f8677916220c22abc323074e0b541e944af85ee06dc0158019095e0c8c16a83d707a60c0c2ab81b509b23b4c120842f0c7a17542ec82008aaf111c28144af90c23b2a17bc4ff05ed0dfe181824086d719dc36f86c913dd0bde33581b705ee20fc198c32b0cf90bde0db866b06620c8c04e8ee305ee1a0c34e86f306d60dfc49f89cf06921b1c4e282d507a60e942ab437f8646026436f86c913de0b541e9827b074a22fa17bc66b066206dc355837f0de60bdc1b5c91d0d9224c217bc09d1dc600ac00c836b0dbe1b244f7894b05aa17542ec83490ea2080417b89dc86d70274771802b003224fc4e783490d8e0daa1bfc1b70646112401680210d5a0e9c35c86b707a60b2431682cf0c1a177c10a89071dae13141bf84af09a31b7c41844af90ea0354450437f923a1b7c48943318662247437189108663218434186ab013a3b8c0158019066224fc44e895b067e1b841b5c9c50baa176410089bf05ee23aa198c09d1dc600ac00c86df0dc6221c4b38895049624842ea895f04020bde0ee8924836f0bdc0db88b1116d06de17b88b709a20dac0db8331095e217c36488dd06fe24c419e837910a1195632a8e7d0cf2214c3d644af864a0e9c257837b07a912be22384ae86ff027477186c90dbe00ac00c832507ae0f541d388dd13de24c44a5837f10e60d1c0eb81f91af9231611782fb1d261d32268c4d1116f06dc41844d185ee1344458c6e3104522b60748e7c90c32314430487b9262036c4d844af895e3b0a268c33106d606dc17b887b1d86134243dc331036a06dc22384af895e140a432c02d003212bc25c83fa90b315842cd436b85ee06dc45b8859074e0cc419284470a0a06d443d83d4836f0cc417b8865036e13f4456836b0ee522b640d8099013a054c19e880f0ee60ddc47d881291270eb446c488b874e1aea442c6830d69064e0c9882290cb0cc440384c1003200b426583fb096a0084207809d013602642a8854f0a8606144328129025e30346198c31186e30d40b0888490cb02742a8809b0a8606142a784c1003200b426583fb096a0084207809910ca30746138c0b18463094610815f110b10644564865899612d4010802d081e130400c83fb0aa2150c432809d026a022c5cb4865813a2214445813519ca2194673488b813a026c0c28099183a309c605815f1015221604c8129025e30cc61888658836209a1b5c09d013206e41b9815286630cc41b5884690a323ec47a436b85ee0dac35f884286d7200c1b5885109fa233442fc3750636217633682f090a3208c19882f70ecf1b2c423433186d60bdc3b38330909f22544a980d710bd212e0c888848ecf154446187670caa2384341809d0a8613f427c86b912a621944588899075a065c442893a8ecf230c4708683013a150c27e84f90d720e341d683b110a21d9c42f884f10ba212c441c113032633aa3b3c7671162035c44147678ece065c0c888948ecf1d9c44980d712751d9e071809d0ece22160898ce08ecf0c5c44582070ecd2146428888501ae2322461c6830a863b6a429c7ff0fdd0cc6198885290ff0c5c479485385ee1dce42186d710451d4e3f487528663230c40982f710fe0cc4429881686630bdc40183a711b20c64421881f0ca60d3c3408397066223443b948e1813a026c293818491b3027446ac68f0675230e40188c306e20ddc466476785f61d9c468c6f50fde19e2466c80701aa206a461c2f7074e230c18d83d305a621fa461c87f10e70264169887304f522d632b867890ff210c369883a90e70264015801905a6175c0ff827490c325cc37189ce90b321644e786bf1395216636a86c913f1214e04d82cd11a11bce44e86c9114d19de4e286c7139d155e45a811319fd134641886c9108d0dfe36f86c913de0b4c47a436b85ee19dc1b584d3088e1404281809d01320dfc2ab815309a220c436f88130132238413d86a31152214a268c8c50de6273c26881c48de7026401580190dc6221c472866d0cd21a8c0ff827c8aaf0dec1c186f286ff0bdc1b584470a02140c04e80990aae054c430833d06f62334371837e8aaf155c36488308aaf111c280855710621b7c37188590c861a0c43f88c312e52166125802b003221cc351885912ce17540fe82f506fd216604e8ee311522164461c8a91056036440d4873813a3b8c355866d11862166428885910e62172461c8d51186036446448d59036207c439c34711f50dfe4a9885f01b224421b5c2f70916123c248836b06fe053c43d86a10d5221cc0e348c58d921b2c4ad4873867a00ac00c837506f20f341e283cb03f221cc17b8eed11aa231436488cd922e233246ac2b90dbe2332462ceed0136231415588fb124e24c447b88d18c02) (ReplayFast.packedGroup 6 0x115c22c8cdd0a8a13840aa845708b205f41468d7918fe045c6a0428d84aa115c21b89d90d2e170c4e187d30faa1f6461d8c2b0ff21fec3f183bb0e4a1d643bd89d5051a0b024ecc1530a0927561dd82be938b26b46f389c51396115c22c8cdc939f22fc5ca49cb813213842a2853108e203144d383b1054614024e4c7db0d36170a4e2cde708ae39b46f3845704aa1a6c63e89c3886e26fe2e187db0f7a1c243af49bd8d6214b24ddc109038926e608581c48f9b1fcc3e649b5838606fc19283d291df1a6c47749b188fa193a3f5c7eb0c81249e01281fc8e6b00940fc43978f861cd21b2c44b0cd616cc355428d840e115c22c8439086a0d941b3830f072e0454065828c8ebf10e40524117825a0eec21c843504a6249c38487010e061ef43fc87fb0ebe1c9439c82bf0582045408b81a3040e0e5c0658315051926b66f3844d1bdd268e2a984e1134614024d5c7d50ff61e8a38dc6f90df71fec38d40838eb61fb437d808181060004040499387c2264c2804433892612344c74385808a10e421985050a02049c2428385014d264e249848d13251c763f6871c8f5f1fcc3d749a7895614ba4d1c4e10a8a05d429784ab12c5267e07d878b0346266e39287f90e6d2276270889c932f0194026808a8e7f1e0439f49938896263e2d985b10c9d262604d80c4930b0eec0d3497f87ae25ee13d8a4092ef25cc729845b1c9d25ce228844f1cad25be300896b84f62c324b3c0c901b9258e2a9847092bf1acc298495b8bf6112a4abc3ab0d131a2419b495387ce193a4a7c04d01551de63fd877892971f542e14003887210d43e987db0ff21ef43928709022a000c05349498e5e170c3c087dc8f1710e421a878a928f02ac057805304ed250e0328ec092831a4419b493f8fc61dea385c7810e1524f62478502924f10e4493473b8fc61cea146c76b0fe61d54146476b8ed60bea49dc09b124a005c060493789c214c249ac66b0d5524ae04c892a9263026c495492d8072244a495c0650181249e09c80a4924b026c490c14d0155247601c80a2923711ac160891791c21ea2489c43711e524460a781c6921f124433d84d291ff108476b48f7807201fa47ac12b11b2032433b472b8fc61caa479c8ed014523c613082d691df170c74080a491db3a042e148eb843e0b02472c6970b8523863de875e91bb05d429744af808a12ba058c029003602c246cc093008204d405048d182de05cc18448cd841239ba464c7bd0fb5230e222852e917b17e4225458d875a163245bc32b048d22ae18f82f0914f01f4386c70d0ff21bda451c09d0136227e18082fd031922762a385048f3f1e7c21f48998de21e8a44ac0451127028c447c46511071c2c3c087aa90f71544282486b87560cd2430c7ed0df52146387884f8ff61f5241ac3a707b120ae089833290070c0417e81828f8313740b081148f5b0c141ec478b819204523b3c24901451d8e38786f18ff61e2a33bc1150cbf3a1438044af81420e161f782498e161e043c84193849213f40c9865f100e20ac41384cb01ae200a0c9c65f095e09240db809d013600b400c841707f615442a7854309fa06143b18193070a19dc4054385849213f42a881b7095e153c3b188530cbe20fc00c802d082e0fec3788899112a0fac365889f114e175434188930c7a0f6c3a882d103e20e120c9c193100d1d8e16a83d70d5218f20c9c19310151bc637883eb10551bd604e809b013230dc60e816118191bc64158019005a105c1fd80db106a17541ed81f1103519de6b2809d013632540b08ce48cbf13e4124465190461d9c41f4215842a167a257c83b05ef092427c82f6853b0e8c14e42f785ee092446181b705ee0924429885f09fa12bc32886c710f519464d580db125512be45186c7114d0bde17b8249036e214c4b586c712e61a0c74588ab0cee1914328866b0cda254c48883110cf21fbc37a87ad0de21ae425783030b3e10043918957096a197a391c0e908f21262378c50b0a4a22b44ab46779d1622ac44989350d06027401680190cee253c2a186b9095e0c0c37883fd12be13f427c889512a6044c1f58d268cef12f426584fd109d0bde12481b70dc20bdc42985510ced1bc601680210ac2241c327849f081d19de449894711c222f404e84fd1106228a257c683089212ba32bc5250d720c1425442f78d9e1b840db885313e909260db824905ee214c428429d84220b2414e42f784920bdc0db45418c52189430f8e6689a3008400c83c58212022217bc32310763c24268883e84930bdc0db802b003219dc19182d506f20dd41e286350c76175410088bf04910f1617b86a905ee19dc1ba837b036e0b541918861067a1124223863d08c222dc0c783c5117e090c12381d30422085430986830d72142c2818471098a1c8c40d83110cae0b9c3b186f10f82150406a886a8e47227444785410622195c17387230f811fc632b87f0917f10bc23848b7836e19dc16a863d05ee0dd41bc8323089200b4015801907b20c0c1d383a30482091c3098201085e19a42b08585091e0fea458c4a10a5d228625584708cef19dc43048878916193a430c861036d21d61d283d890c3214c41f47f186221fc217bc1b705ee0c7442e42f7836e0bdc429c32b1e1112be35c888506d70ec430642f7907e21d40db84af10a20c8c17b802b00320dac43083a707a6))) (q (q (ReplayFast.packedGroup 6 0x2b9a4dfc28f06111f963de87e4937b0f8424783fe936b1abc2f949a389c223762a388dc92ff0a5c30643fb80a20f84247842d07f525ee1e780668173018c04a83df0df21c3c3ca807d00fe02dc05c840701ce0e6c103896a92ef011412e85730ddd01a604a86f90e1e01f405b80f902aa06fa033c06700d125be1e3829505bd252e049894a80d301a41844921813224824b6c5a70be525ae47b807d062a23124b2c4e10a8e14ba4adcee7045d256676a85c0929f02640a6894e928f1064022894708cd252e01c894a8dff1e0437f494b928e24b24a4c0991db9251e3d18703014124b620e84668fb738bc29c8e2c8fb314e4234409184ba35f2047c08f002e02423b8c6690d551da61f0848f00ae0fea320c05d11ed080e17d86411d321da20fdc203003a07ea061c09b00de0a64061475189c6193a393c97708aa115c7304003800637ba1c2c2fb0f0e1dc2001c003089a189c6f443658ff61c9a062c3e107f5000e06280031bce116466240c58006379c22a8e2f070a049c00189ad1bce115c15480c50ea2049c3ec84e10a8a140c1b285048fb3049c6348d61025613842a285031a4211c40be89a68857095c62543858006379c1c2842a8e4b1be4381c7fb0e0510ae22a8e2e870b26b41c28003055213842a2811708ea11c421587510e5a051c0aa87d90a5a12ac2808697085e1c946af8be50fb6347a392c7250496094476c8cf3176a35143edc3c1133d1c9621b85c30fa61fe439287da91df0f9422547db8f1634723ecc09b117a180401380c28857000c2158de68ebf1524237443987c2015c1fe442b88ae38d21c2c09b000626b46f382a909c2151408b838508ea11c41eb892d087210ac6af83c112b214b425b87d48873138404d89ad0a8a11d449682a9022e0f5c23880031bce30bc1e0894b12b2030c296806f0956256c3ec442b89c2026c4d685451bce000c08b838508ea24b40be843704ae25bc34b89be870b115c21b8e371ac231a412b875f0e121c0c3de87fb0fb61be42e1869708722f9c238841708560e1471344398a02115c02e84390836123c71344398072101607d807c8007379c202800308aa116466b4003855210e409387510872049c2028003135a379c22b845911de15342708963113a140c33584ab137a1aaa477c13b183510e64d68de708b2115c001840519ba10e42a6847508e20264270814d0156140c00f84ab117a14b2475c4e10a0510e62028de708b2336c6f384050872116460c443984aa10e421b88ee91cf0c8c0e340c5813615340ba80c503860e8c4da44059bce101422a8df491431a3435c489795f22bd43648afa8ef70ec414f473d9d6e0afa202c9ad0006045e04d8175018a153427089a308ea14c449683b10545000e20281371bce000c08b4405935a153c202472d8136239a202c0031bce116422a8cd71bce115422b89ad000639ac154877b0ea2051c23a847107ae22840aa84051ae634e41dd899f085e3002202c15508aa095447583bb080a250c44b872d0f7a1cf407d81a2880b11540aa825511d60eec14d85ff030e03d4202472d912e1ef4396878b1745101653d840514ed23ae21b8ce90f161a6c4a448a1855211d41eb8471013603142ff84551a9a0eec50f8a7914f6066420289ff097229da44bc255086e27223bdcde700061dec22a8e688ef7379c001811707760aa412a897e822f11546b84003935a379c22b84590006152408b47518132251a08bc12709c21414281811706cb19ac35586b1114214b208bc137193204ec61d89cb02fa04c467640038ef60eec3a889ad0a8a13840018099022e379c15483d708ea23ac4ac852d12ca051c44b850306ca14124b2c0f5135a0eec15483d703060bf423884ab0a023c243ea495b8c9216cc2cf861292b314ac45e85fd12b210144b248eb813214c441288bc8ef71d446f3845919211d464d6854509c2000c04c8117055211d423883d70ea235441dd877b0186009c22588bd0b6614b425587d98a021aac33087d5950629e43648a7e8ef717ec412844a8ea3095408b8003013213844d6854508ea0aa41eb8471086e0ef434d85c30faa1f643fd87e30eb21dec1b382e31296030c00b8025004e3acc22588bd04ee16cc29684ab0a021d4447581fe929718042fd852d089625744ba86c9096e25b2496c0c50c0214c2473c0c1018a009c4ad40038006239c154892d07ae0eec154897a925b000c6a848e784a6315a001c2551bce116421b894b125a26b42a284e100060eec12a81170552026c0be83d712d625bc13d8b0b11ce112c45e85b316261aac33086c9161d25be27089d8925b26b42a284e100060eec12a81171bce116415484370a620f5c496894b8d36170c3ed87bd0e121d7c60c492d813625bc0638027117a25aa001c255022e26b46f38459087210dc4a5800313850a36217846e800705542a28255086e05f4496828d0b8611c42178b7900062e5a146c54509c20a32496c2550d3624b4616494b8a8a138412a8459087210dc298894b138723bc606494b81360aa41eb8255077a09ec47388bd16190a3634b89d8822f27140aa89ad1bce115c22c84e10a8a045c1468c9919be0eec12a89cf086e267c07d8c8d0346051c39c85050ff61a5c4a5428d9bce115c4d689c502aa05f414689c313bb1514238842f180d270e1dd899f1a7d0a3622b8d76822f) (ReplayFast.packedGroup 6 0x193a7d1cc410f413e8638b87aa9f3f1bfc3d54f9d80ba367601c8d9c9f371e5c3d24e8d8b5618b414b80c31d1a177a7ccc88301413e5e53d806f1f193e563d484669f2700e42e08e8101453e4644180a2991b03246464f8f82ea27aa7c6c9eb052e23441e7823705ad3e2e74387569f1316ac3074f878e2e1e7a7c2c03f08b2106c4fc87638ec60fc27c1c00b00fd3a7e20d803f1d3d3a9e13f8f3883c73a9c0f14f81843e0b6a0bfc17f01813a7e74f857318393dfe27584e91eb10fce025857307e53df60318459016d3dee183818a9ef324ac1d789429eef12542074f75850a02ea4abc12312ae047a7b9c4271ee301ac20887eb081d3dbe03583e3084e3b5a751c45f1d453db60a380aa9ed70c1c14f4f6789c212847b3844b1ed3159420a4f678942167420a4f3f9e7e278a7b2c5050a0619ac342864e9ec713842508543082a180c2964f61890a0fba7afc0c91e690eb634783ad0d6d3d763b7851e9eb709ac7594f598aee15f43274f578be21f9438a4f5580b63c8a7a9c03b00b6101437c86f706ca3a1c7914d4186ca35027a8c15713f13d3e24784210189074610c856703a13d362b98e969e97150c2804e978b4e3a5a086c10d020a0c227a4c70311b1161e3348586937f03044df8ec085330a6414d83089e8f01945754f4589c2150c2814f4382fe060418449bf875e26fa7a0c04f00ca3a4279fc17b1283112c4a081229e7b13842804f3b8df21c0c5734f3982aa031a79bc2fd030d3cd60ac8f3389ba04526cec1351b3a10124adc20912b623324cdc99b03493cc601281fe9e5f0be43a682309d43263c7504f2d87c63aaa795cf21034a3ca639d87129e4f013c0444f2580ea0c22790c45d1e413c8e0ab878b8f1602da790c15f016d3c7e24e84829e3b018c22c815702563c6e05b8e8901413c662d58ea1813a3a8278bc50712ae048a78ac05b00f93c4e76e80a09e2301340554f0f84e2014c0544f0784d602ba77ec24f01453bee0b086769df33b3c4f24ef788ba058405d4ef582ea24c2778c0c311a224c2776c10915d53b9e0518edd84920fc2767c70f0e06028a765c5af0b5a193a763c0c9025e1e1a761c1f903fa15fc1784eb7881209fc2c7860c9d6b1d4432785af08953a661f0844a9d2718ec2ef4e8d920e1832738c49f0905399e386807a9a8b11746a24e61805e07f221cc5810871358612782291ac21902729c24f045238de48e872511ed389e0058e7e9b431774477c6a30d3a1d44477864e9b3f0ea43444c35825e30d26cec7250141337e2d5826519bd35e61278e9f1ac31c9448e4d4582c202da4dec0570b0226f26a0c7b90a3d27d613289f49a431c3c38180a49a3f09ac7664d0f8e02029a676c0570b020ffa674c3ad0d1e1af23a1c7830e85339e060806d061133962d58cdf8c5a177a5cac45f172910fe395843e9397272c1f74c998212021a646c4dd0f3e1cbc08a4c7f8c2a177a4fac04f0c5a08e416d896f05c20a444fa8101820e040262dc7010141312e0298263015111fe23f80d081e703c4079803498833a1c05b4c3581920452619c16b024630be344887a985b01544de4c278ada25ca612c4a10819308e2b581e2983b272c1f84be58212023a5dac0170181019e0338086972f01540554b9580b63a8a3dbc7b70f95160e038827f018d15ee2bd85830c9d2de60b1838496e3198c2b0858695d7013c11c808692f70f1c4bd4ae78072028253dc2971d8129de26e867693f3016c05b49f592f6021a4f7c257123927ae14b89889373016c74d499f80e2031a4bbc0a300023a6a4b9c1cb0e8525ae34783ad066d252e14289e4925b05843c388f5801202da400c5a7050a17ca3ffc547126d1ff611a823d06111fee03880c08ff30f3c4dc47f380b61c047438e9a8fdb00e44b547eb80ca3ad2257c093095d1fa604b88f48fbf04a44cf46ef808a1bba33bc0410ced1f1e226894a8f87113449647c184aa10aa3dec3dd12ed0bde30a82f68f0f025c3e0478181323b1a1f7c3dd07dd0fce1ee83f287db0f741f643f187ba0fc208cc097023110261ef8408822b025c08a40bb812a02ea05ac095016902f604a80bc816f025405b440787be101a050c0930141029604980a4814f024c05347278e4e11344b946ed8f0e1bb23b5c7f30ed51dfe3c0877e8e5f1e0439747178f021c5a3b6c7fb0ed900563fd80148e8f1fec3a347b38f861eca0e5c7e903951ede3fe87ea8f3b1ff43e347318ffa1cc23a0c7ff0e811e6e3de88008efb1ef43be47978fda1e5a3a2c7f90e891bae3fc86ea8f331fe43ef476f8ff21eda21fc79d087d1db63cd843e8e8b1e6421f42fb8ede0bea3a1c76d05f5072e3a181ca8e831d040e546ed8e8a072a00ac6ed00291bae375801493d3027404d8184827f04fc05549e588b2025474648bf8aaa22fa4f1c09d15d5048604e8120824702740914125813a049220ac3e3082910361f1840c818f026c06349e187c639c208fc09d023d120e1f28482815f026405740a9813202a2209c3e30825103e1f1840e8ad30f9c2b443f987c20fe21ffc3e107fd0ff61f083fc8183026c06040ab813202aa4e4c3e1139127661f08ece8fc7121428147bb8fc61eea33bc093025e032433b80a6939f109c04449cb8de21be24e4c0570926160c1ff49c58aa224f23a8c4e50ea1270e21385510212023c0df823d046a)) (q (ReplayFast.packedGroup 6 0x108c23b50e186ee0f5a05dc0bb1f160afa86fc04f05d208ec0fc50dd857a0c4c15f50db849a275286cc14701513bf60218efca1af1a9c32750d389c2434a86ac229049e0b02065c0cb01c60452869c5450a61434625285990611433e126908ca19b2e5414290ca8fbf04c40ab83bb01f61f7a81fc45d207d432e7c582bc8fbf1f7c0d18f2913f109b6029826d1d6543262218612959714fc56550c79f3e11aa856c05d083a42b2862c54d08e142b685687c2a18705d449d50c1863e0bb2850c0710f5242843f2843d0bdd42de85b8e9aa17f128483250bd892a105285dc2971fb142e602f815b016d3e9e7d3807c924f005c49350b78e2a1f942f950b588ae41f2859c06b082142c62aa81c6a15f114c02d8467215b3e7c03f50ab883a1f0c7cf8640a15301347594911879a24420b3c1471e2103360668167023d429e18e82eca14b08e417050a38afe15e432750a18f521e843f2876f0a4214740aa8495018e105413f858f0be9427e2278468a13b0e641c2509b841215642c9509982ba27e284bc0710b2a104284ac4510c3211a2809c4592025424e2288466a12316ac7e488a108953ade0318e870f263adc74d508f84e602ba846c3bb058141d6217804d1fae41d2845c9ab0b81422601f841f07dd401e4a18f79200d1ede02283ee8b5315642d487b71cdd404e3c98e8700c63fec05b84952025421e02d8ff303b223da237c54f08dd4216149828f020623440e25083888a172c28350818a9e41fe2118470a0fb0174204507b8a8a11c283cc25701451f8e09387e2a0ef1bfc040491384ae244a83ac42508e141ce0ba87fa91ff0f8c47f50718cbe0282837c0711daf0f8c76b506d879208dc1704f2580e63c92835c0410142220c80f479d828e1e72834c307048d1fde3fb8678a0cf398c20c8e589abf04ec09a8d5ea0cb13842965063826624b2830c05507fd417e02d84531f5b3eb403e505d9f4211a282dc05d083601f23c2c785045d41661d2818706020f52447c88f0141415e314846aa0ab0f8c225505381f606aa101c559040541460958718a09f01c4207504d883e3012825c32507a9412621083f8a08f107c2324f31802e3cc2822c4510c42119a79ccf39034500be01781fea0870d0452d4a1188b23fea4fec9fd14160364508504188a6119281fc16113f140f609d80a0994b053405745278a4e2bfe1d986ba956f3294664857319b515ee0a880a886330c64071876a88c729142318a4286bf15ec1af4ab594c229f419f8a6c86bf015c1ff435986b20d7c1a68b3095672ad41a18ab3067e2ada1a1cab506860d2457f4b0784be2c1a81dc2651f9540be02d8fa700fd2c166fd8afd84be374a08cc0c9008240bc08c4ab5956a2bf41aa8b049b97094c7758dca960f09646c44b01a0762c44580833f160d40ee81d8b0506962bfa81dc34506ae2bf26bec25504a235f260ec03f183a40e620f803f00f940de02280a2a06b114c74d48a780b6229c74d50338f4211a2496ce851d0e1174496472b8e561e9a789c0451e2540c62ca8414a05f1cac38380a6a05b03c401a43f780b602d21cec39d05f107de0fb83f707b540ae22980baa053114c23350279132119a812c04907dd408e23380491ea940866938cc918da3bec7224767808a1d9c1f7501f889a119a7cac05b00fd1bbe1ee86ee935b0afc4d688e11f29407674389e48f0f3a0c3c340f78036005c07b440b8952102c26c501b8b4e11443a250198c4e11a2620c05b18821c0280bc155092a148a80ac2570c36170a809c1550a5d23d647a8114a02301340444f5d8a7613740ac8f5d0e01403e38287030f1a1e8c1f78465090a14dc284500d88a627e2805c063081140261d7829e9ea704a47a94ff18e063a1c7f880a0a00f02240458211021940160268f5aa0071abc290500182a2099c0574fff86520912476c8ed014d05c60bb81710ff93ff60a189e29ff7018c2034ff982ee07127fbc16901813fd64418468986730cc08f4ff38072016c4dc80b711ee01f41cd80e30556081c3f64ff1800202da7f7c05d080d3d5644c83ee8e33011405040df81f604a406480df0e323a1c7428f549fdb005c01184e7028e048c4f180a90a0a0eac1b786889fd7109c04684bb081d3fa61ca81f89fcf17fc10d859c8d0f01e443f45258d06149476d4217806a085c18446858d0a1a1c2254fe5802e00941004fe385363f860b989889fbf10642324fdd829a140a7edc55308e90dce0dc837307a93f660388ec09faf01ac20784b501113f561d8860105453f4e2fe86ba87030e044554fd1886e1e942334fcf8c4e1f0a7e6c45308ce3e8474d4fcb8b5617827dec6830d713e1e04a816109ba3e1c05b4eaf8e0a1c0c3c68eaf1f7a0fc27e4c4e108953f1e3a8869d0a013f16021825d01453f0e316860c9f833e6c3e14fbf87661af23e6c5030a12136c34b87450fa6170a3c0c0530f011ebe3e687af0b2218fc24b48c3918614b41d986b69f7b017437c879500fa01fc204831512b51d963db88cc8ea71d4c3b2474f845e1d3c2ba4f179e2e047a7ddc17503893ee6270852e9f6f11142ef4fb582861e7627385028e9f1e743a74fb3888a140a202c03b08093ec624584911d953ebe34b85370a013eb67cf84649f5705347834fa989ce048a081c10b02060c227d3cc410ded3e960ba80c0891b16bc2d68493091a) (ReplayFast.packedGroup 6 0x3ce28dec0fb22ce0204171821f03fd1b9e1e086af0dcd46ee03884a108293f462d385c29ec71ac434a47f59ec63f22069c0d30dd51e0e3c187f48f8b189c7e845758f8a15d28dcc7a521f139ce32e87c99ce639bc3e487c4946b28d46f751b38b4e186c8d951a986fa07fa51ac7eb2352315451a8dfa9ed70c147b551b78f1e23242e34c8d812e3232326c64d0b0946d62b991aaa367012c2b9825112b146c626584c50a0128d651a8dc89fab169c6e64a358c4e28d410f91b104fe250a51ac99700ca013404384c50996041451a879d1ef2061c4954a358c4e250c51a827f1faa087c8d8c04d1e223acc0a8824b00062b927eac943009a019404384cb09721314313809b09c2466c75985010a5a000c12586971faa119c41e87a30896213c2d285c2a35f054413b4ae588ce245c15e42b78b4e3dc2156c2b7055a2b928d6c0ed0611275612a89d49fa33ab4025857304a21e347e88958a357169c4ac51a998aa469e2138a34a34b18847364583857e05542c151a3825a26128b0c29b133d04960be916102494686038841f082e45cc6028baf17b2189c84f477f8efe1f728cfc3c10a7a069a8ced01b0f41466e2a184e102a2140a8b5c6ad0be545a60a384e70a0d40260ac84dd0a3d10fe04b84dd087e3d7a803c4e702413dc604b916a9cc715cc12885c0988f1fec8048fd88fd71fac62343d1874a0f42623c417188e31d451a8e159ca2106c5fc4c47882e107c20c8bf518e228d6032804d200d1fae20b8071081e10446238f7118ea1fac0e9824307d20f6c7318e1517f215cc1148a349ee3105c20f8bcd00e2104420787eb18a9311e7b8841700e210447ec87fb075e086c14f8605081e03d462391689ee3105c8cc8c4780e210442078f710fd6013c6235199883e2f32845d08b213d45a604d91692276061a8cbd1950a061a9c3a851958a0a14242488750a3270efc0d34e61803639828c8c2591b0505fe036817ea31f05f40638023024946361e6838aa31711142f05189860e01bc4df518780e21fec0b789bea30b05a409050838bca420c2f15183a096396c8c0c427230130be0b484e70286278c090802322fe30ba124c0a704920fba8c0c10922f945ee8bd8d8aa2ff0a4c0b980c6a2fb0214047517b84b2375a8bcc2690d5217928bbc04522bb3e44233502d8d5245748ba40859fb20a4c3fd8065047a40b40428411081e03d473c502d847a3f64149828f0ff60f8c82580651ee2453420a8589205945d613490e4a2e73b5c5ff51718bba1114280516f88ae3fba89cd13921f145b6227916b89ba1d128b4c41717f2106c8378e50a2cf03ec202800901b9453e11b914e8d13106423341238d12048a8b2c419203d24fe0a784e710f50d8e053893f06c5458e0a1816913c6458601180c0847708ec043515f882e258a8aec4450a09427e29d909e91330fbc44c846aa2b711142f15159882e3b5a8abcff50141455624f864ea2a705d44c4515180de3b028a7c2e903f50bbe33882ee8c93190c324858a99cf453420a48d191a2339a8a6c0f50611452e354814f113945263cc87a0936b116c4da502d80ca026c3fe80852059451e3578aa2a233011420c9139203d3e1e217911883c7012c0f14f2388ba3e1a6adc1291e451fae02687ea92ef22146ad435988a625da1a1c3590685307620f8c1c9fd701ac7f54efb89ba3bea08cc12f02313f5e2138fd69003186c4004ffb88b23fea81ec0492079037e01d80de9b970cf46e54eeb84ae3baa048c25f01210dce18d837283630e940d8500b88b2402a45ac31111693c7e2748f1e92b325641f850f186ea43c2062c05501890e063368380a28b198c19851438a6e14128a0c6af15532a9c54186d7155144fe89c8466a27b0f34170513b89ce4152212c06b084a3a4289cc89907e144de27381430a0944d61e082bea2670e8c15251318d52447a1b5c36b0c1543b602790eca25f05ac1e381c2a25b042448847e38f6e1f8c38c512b87ba12ba894c0550151449e02e9038a24b113420e907ca247153c2384f4d84a23d32890c6a9223e061c7a5c4e11e95447e27381490a0d44761398eb2a237151423a51198c6211ca748c04f1d21445e31790f2a22b0a1475d43c580ca0f12395d0f90e563d7a889c4191d594446392808080d3016c034510f80fa0e6c10380e30fd94436278844aa1f3113c87c510b80b63c82884c54f08e9254e1f28952a20f05540604f3f828e139c04c80ab0036007c79f4f5f82523d7a138c2710bc5441621489d8a20701c447f510188a218642334f8184fe3e0287fc4e70286271287ec7890f221e3474386ff0f4a3a6c03f82b308cd078e0f183f0a1f708a485750f98a7611927fdc41b1ff543de02a848f018943d622e80b6a1e7155423b504b80ca29ea795c15f1e5506c60d8904a9ab71aec2c683a70711181e303844a99c7338c0b08d5a915b144c456422f840e08ba878c31b0cda0bba648c09b192143be015801921db08e40fe50e7813a439a875c3b10d7543a61d4860ea16f114c620cc4115cd40ee22f90b69e7700e402d8f3b00fd3c36316903a85e70c7433881f105e50c862b58f1281ff3c3407f40e586420bc2065c0e501953ade22c8eb6927f24fc383476b8c5e3f6a145c76b0eaa0a2a065c0e3019610d405b407b90c201ea873c3a90669439635485e0906320cc4188034a1c7)))) (q (q (q (ReplayFast.packedGroup 6 0x23dc07c821f037a0fdc16b4fa780b63e9a905c6ef241315cc6c34c9f84ba097c64f519da33a4402903c55123bd481629b90409ec3011404983dd0c2e169c2e188ed0fae049c3c68f610f99048e00d8122a407138480952018c2e169c8fe51ff8c4647ba8fec69b027623b28fdc6171fa146ae30b91aaa3f304ec05351f7923a1c9478a51f58fda24728f9c69b026623b28f2c3cd23c93b9e2b58ee69b6701ac7484dad8ae636cc20c8daca3e308e45f251ef88a64572033d0df00cd47b612e8d86a3c71ef46c340b5a3c6092c17082dd043e09fc05a47ed88be016c38087051d0e218405b8e9b0fda01f2868cf25081e434420851eba3d6071a05ac05b1e7623dc09386f703863a1c05a4eff92de3bfa8f1c045123a016c38087051d0e218403e807f01f2087c8f151eb81da070a887c0a30e0a21843808e8708a642d4603805b137202dc887807ea3d3107c5c851e78b4e18642e04f559eaa119a033c10100cd479613082e08ec7016c02284531f9a26e42dd8762a293440422886192291478e0e282df07ef055413f83f68fdb038c1cd82870fd904660228118a3431c0c37887e2816b055405a518f8a02221e2488886a30b04ac0ac919e849301142808505090a049c124513589ce05242824f3d8a8a3cf288cc12f0141444630c91aaa04f18642289026a16b1864228915c9a1f04bc8e78d0ea0e308a48888efca09b13b48c742e3843e0b8c0fd50078286401a0e5c20b03951d060a184e72309190620d864081a7034c03e46eb88aa3dc22bac05d008a024c1ee812f01923c4c05084af0cba1c043c986eb216a082c2ad87410ae9128e0959071094506a629e83c1035136ce2b98db29b7b189489a4003800637ba6d7c21b0b41128e0958f3481ef128c07b40078aa206fa001cdc90006189c6fd4003800e000c20c841f082e011488c8daf1b7a413483c87030f46105c0388ed717fe113c3ec504d882e10646d7904c9b7b001c001841f082e106488c8bf51b5f01146d78109011e087c8d08fd904fe3aec6de82571d733ae483c51a1843e01940228e5904ae41e438488e1057a09fc7605119800e000c0228dfb20f21c0c3d191192342478a8dac4512369478e88c800323b7106420f8bf4a233353c00380451bf641e438187a3213e44648e4cf6f1be94466001901f8832379a7c8c17d02a5256e3e39119203e256c3d287b710c2244a757c45122ed38c67c8901e92b71e243c887930dfe44943209127062a07644ad400380063722489c0d7224d04662268eae8007001c6fd8627008a41e438187a308d6095c3b3846712261a5c29b844f086a411438488e1090a476c8e4800300e2478c28491df02863b047188d3b04fe04641a282bea3c705d48f0c4a11f71472629b844f23c237d403891c8a3c31a5c29b80038006477e0a78508a3b7001c6fd8627008a41e438187a308d6095c2338913203e1c2447091db1fb209fc36e82bea39305d425091c9056d477638186f10142035c3db4ef180ca041c77851db8a7e35a28ecc62923af14fc23551d5849e36228e9c1550ced474603884111fb2086c6234daf809e0f1209fcdaf027d473e22d8f70a39b151c270895e99e31e247b04007800e37ba15bc175018d001e0038c5519e20ada8dac5a70be133c620f841719e23f560268bcc99e30f145e642b7800e315415b91ce8c7318648da42b7a39a18e415b8925002e014c6d78fa51faa00fc8e8844f23a61864227803f07ba32942a8814d049625642b98cf1012e3dc43e68789090a42228e9c3dd1a36365c7b887891d5947466c98e1b0ae618642d389590496329215bc6390f8a189c8e683dd23a2142c22784670f4224940298daf056d474631c87c5124a005c0298fa51b0918e631c8e1ca34b09dc6524639a39a469431c4daf802e3fda31cd1cd124a014c00b8fa51cd2113c23387a30de2422424287a510c232942a8814d04ee14240608ec106f205cc31c81c7053e2a2407c84b9043610546d751cf800e31544a78bcca39b030c7f188d1020624946528551029a014c0e383cb04ed472e26e876d0fc145268a4896c90ab017401f807f1fde102489380e710a9472620a86090a650fb60b48ffc84771bc41f64107809e041c11d51c787460f4a8e2c3a3053d001e0038dee92cf04b407d82e512cd3e0e1f88ed50b8928d62d384570e891fae2d384570ed9078e01f8ead0ae60944114879103c61bfc7c1475d8e761d72003ca350fd6001c62a51c3a04e3ab2472c14709ce02a44728506800f001c6e451c18d220ce28dec15909ba1482846c5990829001e6a78007211a37ea15bcd851b1633bc22782b691cb092c472508d8f8a361a80dcf8303bd36be8938081045236ba79cc62704aa4232003cf39000e41146fe4faf839e15a2003cf391bf62f3401f87a30de20fc42b59089090a1e9443086fb109e1e841ee8faf0c4e014c20280071bfa169c80d84db2382092c2e186970a0e049c8de81cd188d470607d8081043e014c05481fb024e0b8c8b34faf8f461bc484484850f561cfc3d288610f42213c136862707ba03ec2029127000e37ac6e885a7203609541dd813709b6170c7d781aa9e7337ec79c8bcca37f12548044f3984da189c04d8f3921f2119c00180711bea1fd61f187f49e7309b43d5873f0f4a21843d488e10c4e03ec20280591ba60eec4ea813704fe) (ReplayFast.packedGroup 6 0x453c0328105137d256e212920a8e43109408c91e304720984377856b124e256c3908dee92b710944ad804523fd36de6fa8f6f1bcd256e8f18261023208e421286ef0ad6249c4ad872119a9256e212804501461c0c3d18a891779109608c842523da3d0421791ed0232109482580671a9e256c6f78dfd1bce186409a906a92b7109c7a04721885e3a42212c11900ce01141ee895b23da10946a78cb51bce04d478e84af1a12121427381490e4136ce217907a92b72ef465a8def026a01140508f130e0616ec3d190288ec718bc88445ed93ca17b48054119979a046484087631b3a2ef23b1c05d1bcd0b8e211846e823337bc5e682a9008a0b8c4ad80a302321d8c6d98fd91bcd36ce1718045177a32d46d6c0a30e061e8c3808e8708a647dc687c9f903324102171d1e304962ef4022813501f6236478987050ad6218438e808105c6459a5dec0671a9d1d8e033827f0ec6353c65a82971bfa44045b6cf490f45064622987a30f421e943818e8710c22b9c4fc81911e292c3634d83bf06cd2a2631191d68fe703b40874763808a114c3b187f3014523c609c81aa8f0b1ab43ea86cb0da22a5a0b7c06522fe031c0b787848fb31e4c7f747858ffa2f922dfcbcd052b106c6f34067852a457c0334457956e37d2174c6171511019e14a876b00cd02fe1e788d080cf37f4174878500ce0a5402285a70c2e02fc7ec9153131205a42df82610fb21a6c8f98d2d08ae484a3ecc0450b4e0f743ec45bf80ce1e1417480bf131205cc760806f008a46ac2b58b6d124d02fe02291ab0ad6019c14a83dd052623c435d80bf058e3f6a05fc27f0c2e2c340608169017e1a6c2df4b0d924e3f9416582c9072a2c3459086cb163902fe2d3816902de02fc3ec914f137d23c6149828f11e22db611b88d08fb338bc6878d1c8b7f185c2d391fb11da1f4c3cc89b5025e34da174cdfd0f0a097c03382e91d82262403781731ba6234411b87d885d3097c1258067051e0a4c6e988d1079a453c174856b0b7e1a5c0a7838a96c7108c2084a8988b6472c4da4785a3da37f402286a7a41246aa14acdef00ce16dc1f48623052a105c20c919900ca3bd482591811e82460c8bf86331caa0f6c6d686a6852b0a54311806715120a5c7ec91530f0a45dc2268e549513256c31180670f0a2adc735495b8c463aba14ac06704ba0a540848f471b0d0a5612e824b00ce0a544ad8bd11f2e2eca4adc29504ba092c3118067055216dc1f4895b16c610c4544863301863e346c04b639fb20a5c6fe42958b6e179c319825f0496188c03383e9151210c43fd8071052a374c0b7906d137d2c5634d91fa957309848a74ab79f4a152c8a9806f0526040c46883cf1f752a763f287a9220116fe02283f11daa16fa523c5731f0523c67d281750a9a454c0bf8017004a01bc493829303fe0c24162831f03891f661e688f08f0b113c8bb429584ba41cc7ec8d831b16361413f86af22910a460b688b080cf019c20b89631bde019c20f8291082e0a52148cdef0522019c20b85b707d2106420f83db0f0a36b45fa81090c46291c04782d115391e1614880450f0a028c38187a30e0a1e34384874b1192114c2db83e907b6019c20f84170fb215cc1f98485156e04240478a03043e03640f34ab78c46171c34b869b240e2f8a3eccbbd1ede188c3ec8db68f0b16dc1f483db00ce10641488417156e188c66891e91ede042466b808f0a7215445b182d116291a9e35786bb16d90a4612e80670b6e0a4435387850c5e361c5828bcd047247923c2c6a7082e37bc20c8d87179a36cc6f346a7882e107c88b8dee8523097c1488dd2871301ac776429180ce105c8f68291052b47c45e6429180ce0a4420d90811bcd0a461e6825d049616dc3198d87214a2f34033841f1bdd06f60358412816b1a8435387510c9e122c24f84830046103a033c2910ed60a4403380b5008a06f414a86151fb50a566fe80450b4e117c8fe85531ec21a5c12484e109ce38bc77d8d1c852302d465a804523fe37ba10bd1ef1bdd06f666e92011989019e0a780668203087c8f2406780ce0f348f1826102024294317861504720b5c05a80450aa60e240e18697075e0a9c0e690ed0ad646dc1f84101808a02d41e691e304c232d403381bd0ed6154c1c48c070d2e117c7b04067996a478c13080b50552011410b80671572053c3c2406784c20f3411c82d705220a540808066957347fc5fc478583a6011404983dd00b624748fb86ef0ece1c04382856b0ae2218403f821f062a07ec1ca80d701a62ae4102878495d7121434b9206837b247438087051d0e21840de421784c20f340e982a90b6e18cc852910f17f247d473240b5816a2bf2080c101004a2baa05ac14f008a02d41f887910dfe1e24743878f1192478c0e98cb51fe637bc1e6824b037a2f34852862f1bfa16fc34b8388816b478c0e98cb51fe637bc125856b029e453c1e68553071247ac0e189110d4e1a840aa8953016a013c11c90ef05ae398449383af042d02d607c8553008a2f3405a8fa7210218bc22f84591bd53fce22992110f421e9474388611fe62f34896c5512259019e027823900cd0e261e6855303860e2489a83ab2429129e79284a7082948562a991eb038622740c652138aa63d82908c623205116fe2d386170b7d483e34d85c6a41b04ec71643f7827638d20dec05b1e2a)) (q (ReplayFast.packedGroup 6 0x10747ce4a438c3210147cf90929403107472049fd88363e724d5c49522dd265e0868bcc828b099c0a280ae8eff2c343bf85c68b6b158c2da49778cda0bd2028c051085a0f12397c72f1ebd256e26e8d41186917ae26e81590256024c22d84a30142004438087030ede45b43d185210bd6427a397d0090e5e1efa390c53f08d10436390894300ca0a3c1498051085a0432390c0851bbd04360868088864331b412e8daa8587192c355423d808e04dc17280dc846b0b940f2408b9356479a042c0850116361c7a389431ef208f2045c08b209637f2045c085009a01941618417011608d4044872112850b0e04283212152250c161842f132d24fe2a2818686430c844478dee86430c846fd488fa04e3ab231cc04b0c7119de1b287b90a4112f621e8520810b021462a43f788a2113c63c4321810a0b2e8028c5484934304047417f98ce04b461c4085864204646fd8f87010a44b40bf808502123d1c07ec0fd1b0d05fe04280651fee021477a80651a1205fc883867682ff13746fa416f8aa22d9a082c4f70bc5021604283211e910216124817f1bde1aa4042842702de092c4a182930642412c1fb861505960e2c08287a30e4e119a1c5c0450e061bc405083f107de049c1c543f78d5245e48c582050ad612f47588f1282ff05bc6a78321229204d4789856b222d05be190817f02de05fc03280c102fa353c1908045013e04d40a980a70e0a1e341f784851e8905fe6a780850642412c21387271bde14fc44a410580ca03040bf904b0136138408285432242021c255801f0a5a112c2d786b6820b019408284c522420302124cf4712b6250a11ec28f021905be27086a90a860922042c08502de2f9411e855107ed05be0b780858642250c49f80851a9e0b24149828f008a37bc0868de7089a280453a819d0342223a49fc94305260a3c8a748998d5244d2190c4172246105c4a1828f05260c84086917c8d431a8486b446388c629223f1c6ab0c8b19142da44839fea028a16dc09105b50fde16490848643407c6f742f780b6101216dcb071ba905b60b6854d03850a367f985450e021e243f142178916120a0c9c23704660c2207ec2591ba5033607e8cb51e92064c06690031bdd07362a78ea8819b3d2465a80fd019a114c0e688951f0214fc6b48f6f0a7235c20e6cf49196a03f40c98321019a07342b58f13026a04ec6ae41cd8496445c67285e5047207ec87686a311520bc40e68fba8327033430a86311bde01148f7902904961e8c38180a111b240f409388991ab903360c980cd051a37ba066c193008a033405187050f1a0fc42b58767090a0bcc22991ef112a3e0429b91710d46085c09d82db04ca174c17a810913fa13dc6f382f720a90b6e52184271bcd085e34e86a303b2254c17b85ab1f9214e471740cd832603347ed8dee819b092c02280cd1e2602842b5870319ca1e8c7378dfc83b3187471a40cd83260bcc093813b025e347427380cd021215440e3912f079e1ff40ec82db1dfe18741fb4193808a185431882170c62185412581931bde076602290290f461c0c37880a1207a04bc68e855109ce1f8a0c9c62d0c621aa40a783cd113a463444c8e5f12ee0e548a08e6481fb32d408c82a9227a3d2465a893f03b2064c5e681190552016c07e8d9d024e04ec6b6902d1ab9064e1258f49196a24fc0ec804508a60c840c9853720821e8c3d087a50e063a1c43080a11dda41ca0ecc119055218543188d3317f235b40ec813501f934ce022845323de40a43d187a10f4a1c0c3788e8710c223641f89087175d24fe08c82a922ce443c5fc81d901fa483409786a9127e34ca8b3c119055215440c9913d83b22f320c9d13d0c2a0c8408c82a9049608140c980fd1799064e34e86a3027604bc68e81930c3a254c2738eab07ed0c861348320a27b01148f7902904961e8c38186f1014240f43f18127025e139c44c8d1ca1070fc41f7838b8ad6121484142f3829e0f3413486a9071645e4179913ca29f04340475149a32238b288bc24b19ca45ec88b88d922871c0c3d18e6ea22f351c12c8d429fbf11347ef510f8aaa3aa2816c54f2059076602280a30e0a1e341f8876707ba1974051870510c21c0404981d8a1df2f0c12c8bb2a0e704d409d8ba881fb01141ee80fc9e7704d409d8c92895f0b64153c2ff054d0c868bc8321113108162f2918b064214120ecd1f700b63e5418a80d303aa081207ecf13095e028438288610e021974049805b1e763c5406981d901fa0812836c6f101ae0fba801c42f08dd0a362aa828c9fe715149014fbb85b20a9e17e82a69f2f11142834f8d88a233627c0c04501461c143c683f10e061e8c38087931d0e1d9c8f78f812081156e74387931f010816102855b0e9d3e0e22e8fa68643049c19048eb8a8a23aa44cc045113215ac1f8878d0f4a410481485370c2a40b27c0c5ed115906560ca819f1f4d3d8681486151dd9226635491791e821a6430a8445090a450c44c4f49823237ea7a0c6a90bc53bb67ca8f8113713abe74389b89cdf18748494bbd88be13740b090028d331aa484144258d32170a08cc119084a2bf62179122884b37bc5de8425008a028c38187a3151110962128afc915b402c5088f7d13ca083473787cf1159398633181fe937f0e9c307495b851e1c86149810c884b1094377811912b609843908f470ad6) (ReplayFast.packedGroup 6 0x145628985151525488e1d28186a4370c7c90d508d80ea4232910c0cd18a9487e27385009523043460c80851991146e54d8a910a36288a68ece330c4638b20bfcd1d02fe30a268ed21f1a3a04e4675521f826604ac6ae521784be3782500ce15242e280471e521d8baa161290dc2f10c8e034290cc0cd1991485e70a8beea3ef00e48fb4b6b8d5e2daa90ac3a1066d195603780c084270c5c32a420f8426083a7a3c4171e8d484e02980aaa423404c37b520d821210b404749cf80d604244e75011821201ac2139010a407180414f512b8b66112a817c08b2201406e270814d13893e0e0af8f829e433a247904edd808a3b3e7678f20851b138414645e98bd241f2755c03f1dba24725f2c5ab028e139c135862d0162255c2f047fd82be3dd23adc4530f121e3474387930f4a3df4508851308c9083e107803488e71a2c35a43c7883204620f3c09b1d550626214847282e3150c27084a11dae22c4832807380e60622052d003014903de5f2817117ca04240e2897b078e022407b87fc83c300f43ac875b0e8e218480d400583ce00140f04ee18c863b82523c04b148d338e0af81571a6d324e6718c928607076c6c3423f86060bf411f4f1382c240ba2add12b1e26251c381855b2405482e7be8fa11fbd480e3d18fdea40316ac74c51ff80c647ca8fed14509b13a0e7638e83207d0a462a584ed052147ee214907a9f5b01747d6498f931e43d275bd013088a3ada774c6f100d1001e08480068ab7156c3804b3189223d2a14dc29b018d14ce297853309d63b221b0c20705563ba21a7c361069e2cc259ac34106b60d4c59a51f59e423a1c3d0841721f147ce87c8fa11e41476e7908fa1213d3a7601e82291d3947365f18dd58452361a4cdc1591335372e6e58dd496a71ab45a94dbf849e36fa091d00102451bae1ef86ea9c2b476c70a513b813a44ea400c45f10013e8e2a38fa2839f15e40e744ef864e19f210bc4ef042d05de0bb91cc8397157c0e549ad802e3db205cc459017116a623089ac8ae315c42d44941813a2502850c45b21413d962228f64a3db1a2c225511988521da203dc22900723bf473f8705001601ea85bc15f216d3f760b487fa9f4713847ee48ad9d0e1e4c45647d988a6016c7d1904688ab107422a84dd2232197c38085130fb147ae2a68474a3d3030c7f188d093373d7c29d812901f6266a8dac619236928d61ef8a349dd7108c8374dd59dd637527c0c4191f0138c602284191c61478e056904aa3bf00f4114807e839f073c8ebc59508fd3c562338f9f1e293a3653d80711d1918e620f8638a08308a48204fad889a10747d6436b8c160dac45050158b4e40528eac41b1d6d3dd622f8f74a39710a487b51b784ae47528d4d1a903f93b2630083b10d6d2dce2d38f2296a32dcc5a88b731d912d4e8db8b5116e62d4a8dbc6c70d9e1b045ab4ec98db62dd25b9c6e10d962dca5a9c6c70d7e2d4a5b9c6d716e5227e44f8ec8a197432c74d456587c602640a384e70a9e085c2258fed1eca159420851ab8852258a57fc53d0d5e288c57f8a9a986b15ac7a043cb8796071a302c6050436216232fc041186a197c88c486f826a21bc46c5199828e2e5a894c14704d644a28c6d0612252176c28340d38076034a8c1cf5913b146062b08410a2ff13b404e9054a2fb19242ee516f891a3a628b3c70f0f2a1e8c8b3516d8bae11ca3f6c7011d0e2e543f651678bda40a28a7c62f2235452647f80171e9d45060be8530886710cc87a509d8c5611d26ffc62108a211a26ccc039014d159e03280c6843308642b3859e958f055c7be47f781c642743fb47658ab21d92559cab304a6093c6cc4ab39bfe09646c6434395660d0c5638abf06822b02563c353068e2b1a5a5d14122922d2c3678b689b7f09646df51498d9a1b945ac51418dc21b7c3638b4e81df03b407780c0a27b1afc540512f8f0a2a6a23fc5ad0ad1046e078811b08fd43d61f08fc89b5b3b041d780c0832300e420e8191049636b2091c14709ce15444908505225e048a517c05b21e90ad651b8a2f056a28b2890c04323dd3f067e09124a22f0e9c1d08694a20f01c420850ed86ca045286bc4531371021604280cca1271aa48ef414b8296423a843c41f208a3e845ca50858b563f22839c241010d412e086800294bb29ac52e834b1531403e0228f130146049c80747c588321f12820c627215940b620e840494b7296c533834b15013e2e7c589d49fe33a2438c4f618f463fc43d04195883203320c8c453007210740c88f6108ca06545734235808e08d2813c0551e9d3d8601c84530e021c143818e8710c21e8c7b0501f883e03327e1c2970b563f0a092c4ed02492b3e567834b158d400e74091e69e6b04ac79a4ff78a7639127ddc41f02313cd674291cf00223cd2762c0571e9d21662b2859c842f127c10b45899d8a21642c481fc9f3b097485a4f87883a01746a087c29e93105c87b4f47890a031210bc0cf042d3d162a1849d11853bfe276817d0a5d3bb6354838a92271e8c3d287030de22184573891321113ac60678f1e9b5715ac8b84997932e37bc6a7841d00ba2fe620288610f4a2fe26b6c41d148701745214d418f4a2184202467782b23d7c26e86768eff04dc172825b0d361dfa2f5c53b0bd534ce7a58f1f0d4133960ac8a7697f314fc30e846a960f14fc30e846894eb))) (q (q (ReplayFast.packedGroup 6 0xb9c2de8e33070e0c341f59067136615242c6430d91fa22bc4c3891510c6083418681dd01c63a520ebc0d910e102360cb8e7b049649ec2c58a2106b613241db9273003e009c1f184cd072a12fc04682e70b7a38cc1c381d707d638544d9907b0b19075e1ad88c711fa245418981d685cf268443880d91245065e93d86db07ce0f944f8890b117612fc1c889a92516275c8a2866311ae13347798313040e0ac443b8945032e0d141738f00a5171b6c93983eb251313244c54e7ba4f6132441484bf24e6205441683eb106e22e62eb8584916722e41f588b298cb0ecc73d497593ae0fac4d4460f8c1e246406a886692bb27444ba89710d862572610c12f18ca04c461052878cc249e2942d28513da1b944e652858db61b744e349fb8cda49e24f9c9f30dae1b2c4fd458587ce0f842c252758066007c93a8200a507130c28045858cc616124dfc44307470e8c4df528185a60f5a190c3211c95166e1f383e30b3549fe72586231c81485e62692171b9d236e46d89db060624ba49bc027126d168e1f383e30bfe168a4e8c9d113f61b444e649d18dba1b144e849f393ee1b144f9527d87660a8a2c5d1450b1549ee36b88408b3717f42cd4ed185fe3b4293cc68312a531762218c43a0de0c8c33c861295672acc6328c5d049a310a93bc4310996021a2c5c3e707c200cc00f8fe90cc6162a93ad14503f149ce1f08ddea22f110c2208327222e0f52938d271107927c64f886cf0db627ea4f8c9f10d8a27b2938c8410da62112937c033003e009c0188830a4db18848ae45ed9d0e1e4c2f648a78072229a935c67305e92de600f8eb306ee02aa42ac225045a00fc87e83ef07e2018c22986271f9e3f047e687a10f4a23341418e870f26218442a87d116f227e2344c6210d1149a620c8459008a0fbc3b38f550f120abc80e455b88321164049855b0e31499e30a856b227d3b9e22182691dcd48669048958a25719a42c241f3813613ac89541eb83d607cc01a47ad86021eb2710c6230c3a3882567cacf15930cfc1ab8ac8a403361c12e825b18cd41262479048a28302742738f2c8587191c16150cb819e428a7bfc017093e103a78fc8871e3d13c627884fd12ad2c9690c8cbe964319a42e78019003e15e43a8844a962f2c5c52286cd0dbe2c9258bcb1d16421b2458b4a49949228ac1598a3a87fb3dfc1fe42cf859e023a75cc61b04ae432c14280011d713c8679088d8a0df0c8c16a88348ea70edc30a82bb0569196e276914085f30e941d1898885cf038c1c982f8845f0e8c16483d883af196c0eb82e70ea60aac1174f5789c214123d9c48f0a11126e79284148667199427742fb85f61ecc24d411382260cca307c0db01ae216a1e8c80307a1086e305821b0c1d167e02182590145086610c859f07ce00d2797c391040e0c4c7974c3d972a0a1422f8f568e1b1c347ca4a29945230f463d4b0f961e48020b8d06f02e1499613785e48907114c2415263891e481a930c4270b2a42ca92fca99152e1b5c53c4aeb8ae60fcc57585c69feb3fd477e525d889e14e4441d07911064062006ce870b4e1d140068ea28797234408183caa32f46548cb848b0d4104be0978d08a4b702cc066407b849e01ea92cc62d1f952c4618082fd03152c3e92c8b110d7e2c3a92cc6cb0d8a2c8a900cb2716261b5c59247ef8d521fba7bfcf7f2401495e18d832303fd3b9e2f086a58d3e1a944a94935845200f4922469982a21a623bbc68512690e5e02286a921ca17741258ee686670e641998165072e1dda2fac3bd049a0afa0dec6af136a17d421e858f0a3a12540de52558a923aa2929c9211fb63294928c017058e3b0274bc4ed023d03de2a580f68fbb095c74b87d30fba3a1c3858ea3000241e2927c27f0d5a183a926c2511c01490e12882292485358620e8d60a1fb016c229803f083e43f2876d03f02c2137406490ed0e1d15d620d8574a497117414286af0be949266d681868b3301d42cc8410a48f079c27284e31eb230b23e4d0450f924492922c05b1f2a1c3475152438c364332920c06b084e3a4227dc4fb09ea13fc4c9523f8b5618b48ba4e9587263a5491f51ad875e46b291fc65b06ae0b9a072c66701c948f608e886aa47711cc44285e0a4733c3c2c08ced091a13fc138508f82a2423a91bc01b023d48d620d907ca4673a1c88551b58b4e117c3cf4f918b1e46d2517ce89145d3d1e214847696d33d4c7a380de94e3016c538493783660302479c03911e5151e2a38175126d2bbe3c08d86912f2bbc44b86c50dae1b745b440c79f22031a56fc6af0a7a2b7a918c423220d1c9601c872501453a0648e8e811d2d432e142845f21951c963928640a15f107c857522f909248b63658840a41b08e49064f1584fe29c674390348b77298c19f8a7086c3107c01f805b08a616ec2338fcd1e2a42bc3d08207062a3a1c1b080b70e9a0e6c07182f8a457107c78a4c1d80b63072914c12f1a2d489e2888c52a44b19e441a86130c6946de34a895286ff0b541bf83d899c304bc09a8ce0989309746fd47ef9f2e439218bc7ef062d19e61d182cd07b10c5e18b8678987b31241288c3ca2ef106c08c4f1588a63c525efc0031c112a4e27380d189c60342514d1b71891288622185e29057107c8bb451b873220aa215ce01085638ca28ace2d17be107471145118a36145451485111441) (ReplayFast.packedGroup 6 0x13fc4164213842a02241f38033003e0f94013803104321a0c151821310620a7441e86df0c9e0bee3308840853b179c044868307ce0f942fe864f107219a4330866d106e210440e88cd0f0622d2109c08904323a2c4068525105e03a41d38fbd0a161a0c10a83e707ca193c3308213108108660448849053a20f43638218853b02241f383e1053a19a490e429d890a0a744199273042a087c1f0801f004e0f8c0ee846d24ed0b2617d9272853b02243648219862e210210ac4850112204410a82a31092086441e80890d8e214c420421981120a8c42482d510a6100c939884103ba1b24419846d0c750856408808907ce0f8c10c821510a63174420829d06f649e214ec84921921b2414e8937106508664088219137e0b24191808908860f9c01383e31f7a0f647d2829d07310b2622183e707c60b5416483988807175431a437b811219b433482d50066007c2ab8b7906f60de435282011452238c06d88888437000c66142198886007c016802700620f8c10d82190c15035640e80d510090e966e2828519610e6610a860c87270c04834439184223b0210ec4e304390e3e22288c283b7024c0ed435586aa2b221bfc03f20b50dde3148e2086d309cc34c4351821a2f8a1a7c35b069d075e1db81d6864b01141f840eb81d6486a18cc54323c10c5e33084ee85470e9c15140b9807202e2188c4230ac90c3601c87ec861706bc49f43038b4e15c2117c7f51ecd08763258f4484070c0425341db889a251a0ebcb5316a106ce2288b06832f010c7ce4113807a259a046c3df0fd5022642281b3011200cc00f80270062210436a88308113065c2658089109202340eb8113032e41bc23683e1003e009c1f1830a832f065c0ebc1b324e1065e0d9808d02260224939844307ce0f8c0eb832305aa41bc10a822f07b227dc4f3890d074a0e840cb8653041a23044a681db05ce19cc49983110fee080a0edc2d506460dfc2bf922483af06cc046811303b62044414859b074e49cc019802706060c9425a8679106a0874154830901da210432984c103ae0c347728316861b21fc20d882f101a1c8c41643038b3621043298303040e0c3441a83d70636201434382ab103a20541bb80d581aa2022186c2a90d0e2012181c65306060aa41668857121208243434303906a0f5c18d833d060623e442b88fb11be0ddc06a888c860720d417f83a72405080e2608880836749cc0d984bf04060bee1c884c903b9080e0d984bf011a0c9c089808924e6080c88b83d5074e254c33184c905cd080e0d984c9036612fc046808904060c344d98933099a03644404203822602340d98327106a49cc77384bf0b0a077641b882907d620b20d9c1b30119075e1038209121106ee0b08cea8227023408981bb03ad076e0448848837706e425f81bb072a183c426889101b2226a0ebc11303670ccc2208500811b02344124113811a209442086d5011200cc00f8027006220c436a81db024e063c2208031036606ec08f880d1092201408981d71041044e07183a70da620f434083510732146c08987750a160c644458fd30c0220e4106881883b749bc0dc880883af0e9c46a40898112211435f8840832f110c22083a1236d022635682fb0112065c25f81d7061a076c49784cd01b221f20edc6c10112065c25f81d71252133406c887683af26bc36089a8832f065c36086c3138d065e4f686cd139902260448197099e130c43e8395135e03644974197872202240cb899081130e4417d86ad0d8602244e0830d099a0e4449184bf03ae2682044c6c30112133c26484c310da0e544ce80d9123d022636182fb06060224199899c81130bec356830d099a12fc48c801f004e080c0e981dd03b623a446582d30112090a101c4bf003e0e44019820311960b546c382010c1e226c0dc90e084072464019801f043e080a181c6c324e60fac1818980861b110c220866712a61a541b480e4860749cc1f584cd072a218c06c891485f71ab4046927312e2257436084bf12d225541c884c912c20fac4a8408da4e60edc04686ad0d8a25744f989f1099212fc1c88991135e0fac4ed408d811a2112101c1ff0605065e1ca89db24e600cc00f83eb135e199419881ff11b5023636e927b011a065c4e892851d92190c198830c832f023493d9273097e065c2c584c90b460b9c25983b10c023b2429386bb0c8619fc347850b099a0cc410188b307260e3c46589a510ce0bec4cc438f87d6234c4e98871136e0bee189820901ce100c17d4203918e25e44c1886312fa24e44c38313041219640738479071e080a2c5c1970db649cc4ba9288832f1b6c2668391135221dc06c83951251023693d9273011a065c25f858b0b7a27c4264839105cd16f636d927308860f8c259852718ca19fc26684c90b7a1d841c8860c8b7b179c2de898b118e25e44c1897d0bfa196423c8765130d16f645783eb120a234c43885bd136d22be48088cb10ce26642dec2b100f2039c797458ba4e6451426482e718ca190c19842e7932a277c1f589b2832f1b749398197061a4a12046d27b0dba023494282e7061b0c344e083919172162a186c56b119e00cc00f839503fe0c0c48f42e78dba49cc0cbd145072a0cc44e0891f0cca26741f58981099e0364436408da4f60edc93983e707c6065c2648e7b04960d6c2c58a21097e02341ca8215099a)) (q (ReplayFast.packedGroup 6 0x22c1c28d870c321fb441643859b0e209420e83851511022e6a785b51ada022c40c8461132e20ba045cd4f0b6a361c30c844d04a2215c02a90f7091e0ffc20b856b0115215e6a785b51ada0aa42db8bc5215246bc78845b5904a361c2db803d01f63eb429d8de300aa123c1ff8e6b1dc216d441b481d807a410210dc7831a9e086c0aec15d1b0d086e20c85b708c2086c30c85a72202223c3d1884f06ca1bc440e8857170e4094026848511ca32047af8ca31e961a5c2e1824b1d65207620c8a42843716dc2308d870f8a086c3438bd1021a32e2343d1130f221bfc20c86868f0715bc6fd47238092149420c8063080a1c8c25947618832018c3c1840521fa1bdc45690888adf20743b0882d0ade40145e6456f9bfa14946e442138832018c8f9804b24163f7c109815b0f461e843788e870f260fbc1f889e5142215bc3e7c20d1cfa1f3c2c84761903a353c6c3876110ce21b420e806317f121b66f1912916d234fa433c41d1bfa24d46e447618ec2218e29f8fde90b71bec0894857932e000a40ec81d1bf52136602884987f6392a422c41d218e20ca420c6210452433a1dfc3c1077e380241ec18515b520e68028b90906f026432c483380ba40b240ec81d1b0d20865ff83fb1c8920766a7881d200a118434a8821132e2e42410d005180d20766a7881d104220b2417cbd907f6381a416cddf10530fec5e64825980e0fec72648219a9e14fc20c8d4f1fbe1e8c378880907ae20a4230861d104a38041df8820905337342308629104b0f04410c63b14f9207620e805d17f2387c29f86a58d4a477a34ac53f0d292036408880c90332e4440ac3fb199120463518b30901b138404c844b043b087476548098d5209cc88e8151006e420a402c03f0d1d1fde35481511ead1fb61c287c28fd70c6c1764755821a37220aec7c50f6a1864031844d0832444c8f987891d0e1e4c7be89e52172402c508815d041a39dc3d787548f6b113420c91c28c7f0fa490483db08622a1a1c2c41d00c647cc01e8095089a1e843d28e870f2621844f290b9213244947f78f95041a08ac1c287d10f6a125c31f847b146a16423e4c0fb1f051e1e4a582851f151e0e7c2819918391dde84483f105f622b437b477584d63a323b0c05d08323502391c5ed0ded1a967cf90568d333a942254695807a1a3e07d8fac8d0f01742024685889a028c44987010a6e3ada0f5ca1912ee282a00fc01f03d507ce00f81f28d07007c3bb4681803e4432079c01f01e5083e00f820e83cf007c0f3467f803e3c62337c01f2109199e00f8eb48c0f007c3034665803e4242331c01f0d09196600f8fc88caf007c4a0422f803e08ba329c01f1d41192e00f88bc8897007c2254035803e00d2216c42d0871183e1d985298a520dea2dec62722b9168e3548205889a08141258e310ece22548078615090a14dc6d5420587161e8c8b28fdf0c2a14dc102459b8de20c922c5c2750bbd092685382488b0b106404245658c4215922b8c7871a8914962298524819f051c0678f168acb0a147e645578a7217d448b84688a4b252c7d086888a37007c92344ff803e059c7bc8065009a24ac0618099015a42140c3830101de41ca26bc69306711356133857a899713842a19012898f00f43d187a10f4a1bc443083f107de01fc0eac1d501a5130609890ec896b144c7f744b3889a107489f8f5522ca3f0485685590cba1e9410488610e9e0c541bf44a7a27e39cc7aa4479844a1f22236c44f1e250a2e071839b0515022e04584668887136421584d688832b5c56e83eb15b110ae33789b08807000c65e43e78d8a1b2c55243e58a16057c57f43e38b4e186c61e43e19f421ff21eccf6f1b090e6609a853b22ad0d267cc81b2863b29b450a834914c10bbe18e81f105dd0df6768913286f7007c45091ed0d710bee20e8e9c85cf04ac6908ac685ab01c47ec827f1f221052169cdd51c310b261be80e485473754703429d84b6493210ccff71acd084e2268fdf1f3610220eec03f245503563d09164811300fc7aa403384221832018c285005b011477c402787e63b54731401f804e007c018802d105a02243359279245e084a018c4bf059100b62429273005a007c01884cd00660772018c02d003e00c425980d5006612141099273106e0b9c1f586cb1319035600f808907ca0f8c34186568067084c91680890cd20dea018c02d090a009c00f82c909a900b600f84c90996007c044802d01b6036427e884c805b007c044802d10f2035c27e88a4805b084c365802d0112216c4fd8880805b007c04480d709fa2022013c02d0112209441e80270dc24a1c4204027805a209441e86cf1091007e01688250066007c01380311062022406a86e305f5085612a8d74842700b441240d5805a209404486d106f500b6044885f04320224109882d042a202406a801f0156110c1f38033005a009c018881d09f220c414e83a111de208413d83490856205214ec2190112084c416866b01aa0f4c193927910821b2442442198112035400f821501560cf41ba8379103a20543548a2903a649d43f8884081ab022410c866b24f22124151829d05aa0b4c0448219003e085401986c91082131c7f490f101a90a8e1518832853b0e64151829d10650e6604482190cd60dee93c88488547022427c8218853b1b3441e4219842620b210ac0890426) (ReplayFast.packedGroup 6 0x100431f44b5812e0f7c26e919d1bc60f7c04b84dd233a362c25a86390262375a2dac4611242005c4a4840114f632b40a68c4b129e16462db863e86a305346259001129e2e241a88bb3092f04c41728a0b21820bb418d80e78aa2071a06ac1ab0802353c4a78303200225240a680d50b6e11841cd8e2f0262039a06ac0c90a1615c40988dcf01aa125a2bdc5b1110d15962a883ca896b01740648097089a0f7c88984c70f1211947428793096a3cca244cca9090f000c6e044258b62465a1cdc14d01323e8c341889c835706ac1818207831e027c3c0829c8357353c4a48d4f0356081c181c07f1b91081e8008fab1c6506ae0d58d4e83972f7c66041ab826205344a784610802039e2188a0e80ff039c03f81ab07f6353c3138f87179906ae073862700fe353c7c381cb04da1134073862708ce1e84743807f03560e6c67f81cb08c2081c8f18d00840f34040738627089a119c3d488e100fe353c4ea8f39040e1e8c3788049204a12242438c89089a189c23387a30de20fc412a87a10f26213c292900b060610943b2439b80fe039c226862708ce1e8474381cb1a9e2b1c1cd826d0b6e0aa4230868687371134073862708ce1e84743807f1a9e2b1c3d183651ebe213c3d488e103561bc44ea827f128609543138cc9013240942428cb31e961a5c41c85c28357189c6a786951a9e2b1c2db82a908c21de2073c07f1a9e039c1cd81cb04da48e471983bb04da38cc02e8d4f089a03ec81681370dee1bf43c9873b1fde06ac0d184950a6e14ec0aa8fb91cd10e6e0e5826d03a6039c03f8d4f015a38cc2b2839b1a52322c3918761100915960e580ad055215ea1cdcd4f0fbe32da073c1cb01ce02b469e40e781ce072c91c839a8a3730b404c84330c1616d21cdc3fb1809072e03f804681cf01fc02382a908c2039c056851a81cf32d403f8d4f089a2b1c74387a10c52119a03fc949089a072c31384670f4a21844a780e70b2201741cd8053124a00ec03f8d01190601742b2439b80ba113431384670f4a21842db82a908c20e6c001803f0e6601fc2b2c56510a9039e0e58591103a039a2c8c1cb0b6e253c4178bc48397072c684449781922f0c5e581310ae1072e4a4814d03963c3c6fd41cb855211840e5851b092d137e0988a14892f072c04b894f1bc201244178d890452125c9228cb6892f01741ef84c70eee32da0e5c14d129e1184200814b055210c46c38243141e28c4098822917c5039e01d805d0192025c22683df1f9e189c3d187a10f4a3f0400a879310c23fbc03e80e70abe082c04b83df03961bb43d887d10b22169c04691cf09be125a422ccb51bfa3e3c6fa47af8dda1f442c8473399022e0c40e8c8a8ce319c483045b9971a2074665439b9a522e7c40e8cf4841b0acc7ca41659efa27948058a110736083407481650f5e1cca2b8c0630ae1035601f805d07be1d6c81f8f2307e23a1c2dc80d49073169432c4833929e011a417c3e9055211843bc8bcf1736018c31391650f423a1c3c98f7d1a8a28440aa8bcb092a25923bbc7771fbd1fb6128824d1c651dde01f90fd0eed0bee6608b9305f6329a3dacb8b00062f4a3c1cb8d0f8a2e1a3bccb8900062f123bac4eb08951c6e29b806886cf00fc7e090ad04520d9a352c2ab16511a567c38b9a8d1f000c65a46879b9e000c655460b89d616cc225457b88c2146e0018e4a89ff3e1c5ec4403815a37ea1b3c03f083a11348568209094d031e04d848f09c2150c7a590f5127a16c42c383ff0036005c69980c6853b011c62a408b87f631b2023c0470115084e770877082bb107441640479a9e011c0ae85b70132361c109829d1042377c02a83fb21ee123c1ff841721f21e8c1b28f5f174a051c2738507089616c42c3429d8b6e107440e8ddf00aa123c1ff8ee1053a15ec13388331c3221848dc429d8b6e374c14e814709ce1dc4283429d807a0a7429d868e853b017469b902d0e36044a109c5b7013219642d885b3110e3d2c2c390611bbd05760ae84190b6e11846c3804b0ae61f143da91390426100c3438bff021a32ca109c5b7013219642d285b10b66221c8cd8f4b1a3a1a5c12d8a46808f353c14e821306ce361c0238de107f643dc2478c05082e2da407d8d3d1f061e742a18e6886cf361c41680990cde107401e87c91c8a015424783ff0aee2da42be87511a6e051c8c642138bce0d9c27f853f042513fe031841923e636e4270854320261e84431436780c610648f980990cde37d214ec29d06ce213427f8775107113fe40c84ff0a362fba1b3cd4f1b0e107402e83670c16336c53d8405200226b437c8e3310b634f2305c0990b5619bc13587750c5a43945f28cd7133632221b3c05d083a353c6c3829d06ce38747258055091e0ffc77085b51cd214ec35245b5a3361dc47a543678132353c33783671992335c5cb899b028e32221b3c8330dee1e4c892858f013219bc2d5844d03ce0d9c273853b108a1854305851b0d5a19dc69343678a36391214ecd4f1b0e118420c869506ce0a742da8cda853b02643379005053916d68258bce86cf10646c3846106ce0e160018cda86cf012c04c866f053a013488e84ff19ae32fc66290f9049a0eec17281370f460d943bc86f11ebe0d9c1f78c890d2e12148b4429d97222ffc0f390f909ce1e8c5d283651ebd086e125857b0539022e3c1821b1a9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a47188253094d12d606a8e350c52094c7184409831e03542448015081205fc31481da894f3bc465542fb81aa011404981d305f50e161c28e4a892f3c7c32744558d524992204c5ab08030274273844a87bf428c1a8c26f1e810bee3148400805f006c017428b8b5e1dd2115c5ad1f5d081e3718b368127024c06a40c78832113438087050f2621843c6907d0c82449c3db832504120c542ac865d0e9d024e6c380c7012627f41154093818e353c1158093018e1c6410380c7083207560669163025d024e20c805d01260f7c380870510c21e3432087b703aa0c92115c207018e10640428bcc818f031c6c342238036255a0cbc14f232d0646381815d8f460bea063c20702ba353c06381911059031e0ae8207018e377c6a78a7507f6353c22684611032026c4cb8825052e18b433781e71f12208427386ad0a7619dc5d240c782ba377c6a783fb018e29d460240c782ba353c7e287030f46081c6ef8015105a10740cb90f91bfa32d46fa8297018d05761158ddf02ba1544247909301f905760ae8043040e0aa41458223089a224c05187010f2628447438f7d0a261c0c8b3915d0c2a209434288208517010c051870102ba11348ae88930e16377c115820706a2017471b821f0f26113483e858f21fe0a2c20485ab1f86335c0db90f48813101c55b861d1cd5101e30e8cdc85171e4c2268fef20fa185422a828a86a3206455b8539104108ae0ae822b1892081c414805d0086028c22687010f26101c204915d0c2a1c2c1548223112643fc1a885e7108a11562c78093089a0f7c286879f0b4a25fc22a8c8886a30174226804301461c043c98407092a081c154822322ba224c1458351032e33744d18e6a86a3336c4d18e68851701742268793080e024c286835108aa34fa115c043089a1184725825d24fe4572111c06300861134051915d23ee38dc38085ed0456088c74389e505163df21a8c3df06a1081e1038dc8891310642d144798aa22a12103c015040e3152219d0370e061e8c38288610e021e4c20c87670dde19742268045008e11e43204207840e361a200c419089a45943d08e870f2627948058281094d081e2268207083201141b7c24f0c5245721b3c5ab0b150d463a287930bd10c0e87f812e85f7188c390420781aa361c1038dc8853b1694225420b889a107401c8046840f358441641ab836e19ba090c623022314e424140d5802a3152067c7a30f4a1c0c430891d057223da054c039083a113485587c322ba1e84155901c80ff1c6c6a7404784ae16f200ac0470f02027c00a809f029a0a7200ac29d008e3c4403f8461080240040918015083a2edc20c8515092e2e7a044c7eb038d01fe02380550416098c86c8f490029011e02380d51e92011e00a8147008e353c90984b4808f011c03f8015027e32fa03fc01502ce00540a39213002a027c03f829d09ce02642258551028e139c44c85050ba60c0a03fc1ab002a027c03f813f053901fe0238015028e139c04f807f090a140c2a8829c80ff0224313807e8113332c17d8049139501fe226807f0f06022465040479b9200540a380471e1e16dc06780a9129e15ba054c0a9019e011c00a81471e1e18a42db81110a4a0d9c5e841119bc635fc49a8bc4819f011c0548629002a051c787809f053a253c33f85e70b6e033c6ee83671795033e031844d002a051c787809f053a139c33f853908d61e847438793016e3a6c805815504fe163c08f81210162163430885d910f502a600a8147008e139c787809f138a0a72023c2071c3a044413682071c6600540a38047129e353c05980a90542118473683770c6e04dc1428abc8153011c088820706a209b4719894f1a9e0eec00a8147009a02a412580cf0c52179c0e9844d080216a423382810f4237843c98049094e402a067c26d09ce02644e480ce86a3253c6a791ff1cd1081e1038dc8819f194c21980ce840f011c4a78d4f00c647cc00a8147022209b4273844d0c4e119c3d08e870f2602dc5088155092a04844b585351be904464198047802a051c90981ab00c6025400a814709ce044404f83df053a063c10383511b2a38245ed84c722ca15442818485204a1e243ad804686a3027c14e835117e214946048015028e139c2a88503090a122c24890250ca61d6c6004351813e0a7400a814709ce154428184851bc243f481242078c46081a181c0b112ad081e00a814709ce113403184670f423a1c05b8155023e006c0548121013e0a742a8850506de09da0d5d199002905961e28cc881ab10646ef407f8b6e1f142dc40478bda3a1c3c98164802b081c0d580d5002a01fc181804712920d446c38d0d111e349a1a8c921002e29ec64143038b6e118464280031a22082e4a48046835706ac103c781060506ae181809f053a252480080d50b6e00541cd8d871a4e444c3ad8d0681ab0c0c3c08303002a027c14e8fab1a79005610380d5035612d40e9805d012e0f7c0648f87205a00ec30c86f90dee00543c991250416157c3d7420786a2081c06a435180fe03540d583510b6e118428d848917ba186427f451b80fe03540d5872b06a216dc230851b0b6e1184244c3fb0911146e5eb851b0f6912d60c7804686a303540d58ac71d0e1e8454440d58356353c4a7814d060640044a48c4b015e092c06a83510b6a12d431c8cad2186377231cc5b708c2) (ReplayFast.packedGroup 6 0x19bc0c284091b0e338c226808b1c5e34dc09684410a7e468a220c7390e6e0d9474388f48117012c229806b0b56110420b90b3081e165424a808b0f721efc3dd87470e2e1e9c81580b7213e002c30a82af0566308c6d04441a1f244e43d1856b0de20fbc1df83d7090a1102226d14119c6346470c8e01025a24b439b83248883109c220442d884e103a20ec815078e021404c804d200a032c8a0911d0cde0fec6b38e071a4e38947228ce3025a14ec49687372345022e229815f0a76147a042c3c701960214045841d2282325c0358c8920a21c04381876f0f4610b47b78cd6885b113c29d90f92012105c7bb441d810a3062045c815010b0f1c7b7842d0116114c1e3914100d6032c2d58185089a338c042880b20aa136c22a8417081e12543f48ce31a6e04d420e4455808a05fe1cb861522ba44fc1258c34810b4504671845300d616ac0bf8f61010a105c20784951bea107629d841c810b021487c90290c523862226c44d085b0f1c7b783c72282032c2d58185187231dc6148ce30a76202c511905509e604a4503408b878e3dbc045842d08a60f1c8a08d8719c6010c1fd8e451a4e128c09580091e3510ce1278482885b10b4219844d878e45040658ceb1ae206ec26e865e8867032c1fd8c30885b3dbc1e3441d808a114c38c91570e021854743876f2056493c29144098196353a1b1c13715810cbe0af886e8607012c89c40dd9b0237441268dc28197032c80883c681970f1c0658f6f2282037407f8e2d060631d4129832e8607364465d8c5f1c260c0c68a432f83b63352065c0cb078e45047b78c19025e010406e8cbf19ae14e4314844f22ad032e1e380cb01ff053c2a89261232d032e1e3914107f6063c03b80ff1ede0cbc02083631b0e36fc81b87090e021c1438188e11d0e3a1438e87a3081238bc70c80cb1a6d1026229853908d218a477d8d1886c72acc693882109ba4082197cc6718c630a463b86290262102207fc3c701bb16ac31681090aa2109c930808f09a223bc8ca8f2d1b4213d48fe40cb877a18a4172813b01920b041b180dd044e088419780cb01fd10666df8d8f04a6366a204c4530a7224b481943c78152379a1c2c44f08a6333a1bbd0cb06bb050c1ae4241804219ba107c20f04810d8627381e686bb139c61943258a7a464a181c2591df50b7617a86730d46141a15dc147015d082e13990e48377057c0dd41db9bda3bec68241d5808247e20e5c60b0d31069e0208ece832b0334720416b87820afc75381a68203203c41d82bb104503568e68e00819f033c71640d1815a3152067c3bf077a3552063c35d15d102a600a8dee8127034401a40158126188c00a40238c3a39b200ac01501aa29d46a7802306061f1a049cdfb004626f4049407f83b62f02011c0231bbd011e2d788868047035400a841d0126074c023820b032a035402383c70045011e00a841d01aa011c05980cd01aa011c2ad8127002a00e420e844d01521e8c4fe807f1fbd02a606a8015083a1bc43db80470152156c06380cf06ed02a606a80390126074c05484b2819f121406a80470ab6049c00a803900ba024c0e985e7019e12cc30a891301ae3f7c81c85370dee3ecc8ea4047802a107406a8047055205ac4fe81d51a9d031e00a841d01aa1bc4192856b0f6e1c0c81b824b0c2a00e47db91a10a6e035c7d640478202005406381cb002a011c130c6290c3a3732063c0d50126074c1308e01018e40f2130c44d01aa10743d184670df2190404981d3057210ca0e5c10101aa1184381903704c238cc12981ca84c3005420e80d50de20c942b58703206e092c2d58c7f008d040606a80150072024c0e98361055212cc30a82610f221bfc4fe86410202353a130c015055205ac09380d50072024c0e984b30c2a098420e83250ad62ae41c28fdf0a6e10241e691e51222070c16e82332359102653a8d4e870b0354489801486c30354244801508c2072c314804683b7094c5e141959f0202e41b0859a819f107403180d5015243f493480cf1f020c947ef82b9115a1bdc320416b81aa024c0e980c70e31005600a8bcc808f035420c844d1226119a00ac16b002a024c9068046802b353c00a80d5089a064446c416b81aa005402383c71bbd05963a88506808f0fec6ef801501aa113420c8045008e3722011c44d083216dc23080450006011c59240159bf6024c0b289bd0126099411c804f01aa00540938135025e353c04e84e71932008c49389e302d6112c32b85c905e505960ca85e701aa024c23081650b02076c1c2813b1c0218ec22a4385812610e420b80d50c3a41aa0edc0d50082024c21c841719da16040ca85e7089a1184936824b091a3a4a0b2c19501aa059409d8135025e353c0ed8e25040b154444c41db81aa04d46a7812f09ce04ec22684190912380434487a30aa246820b2c0d50082035405087030f461c04743819503b6024c0278e071296411420b81650692353a0edc0d50c3a076a0cac0d5040a04341c2819510910e16049842d002a0e14726858501a90e1604980d513ea04d46a7401581aa00542ad8dde802b00540868a9108323322102c2051bf610b404942fb84a6375a102cddf040a0bec6e4420588c20e1420c80d5012612241028409197e387c700809b1de2079c2d58d4f07ae1a0427b83bf02722b2a204c0d50912024c25a84091a9e)) (q (ReplayFast.packedGroup 6 0x143636f86cd154d03fe07f8a9889ff00f427ac04f139d13468a28fea8127026c038809303cd133e4098dc9101e0aac40b44bba28a20fa1a2ca7d14da0d1455044b5903e206c1a5884280671bcc1918032881703046d6840a8813102425a86e10d9e2a9a25aca9f0d962a8a259c8b7211a12dc2cc44b195422a7c36b8a7c881f039425d84cf1e62103a22ac455094e1b8c36a8a80894f29ac53c834515310d1e2fe83e684830d1c120408b811638b2251ce2d20ae3802246c96b21d20cd2103cb3f040e2cea244cacf157e2b0c1a28ac088db3b4c328445594de2a941a28a7e87cf2aa41f3913d14fd113650b8a190dae2832220c41509621042215c3b306f510762758f62853705ec14d440b9fb2030c2ff8ce6874f0e9c71643538a7239121a3c353068e410a1a9ca5906a6299a204ca7d14fe1b1c54143fd868e2d0a1fac35306822cca1d3c08b1c5e14e4542436f8816134a1b6ca5b0b760dae1a2835714b100ce1c98033048d0d9e8e383a71f1100ce73c8032869f19ac7824195832a31d2193c02b03f1022e0458be285472d2c5b78b650d962d22054c0a916020d3c59c8347168907c6132857f03e222a417040a9876e2cd4580408b883e389201ec03d1bdd02160588ffc807b02a46f38d87010a2f34045908f007909d67228d271336359a01ec08b01323cb427184e5007a105c20f91831bbd00f6045803d04ea0a8c11485ab227602643378cb51a1211b46fa42a386ce16ac89d80990cde32fc68c8e1902c20a8c8138e06854714e43ec427581160264796808506ce090c27184e5064e105c20f9183054609d2193c08b010a0d9c12183271b9208a4515824d1ba50c9e0458099010a0d9c121866f04963724114836b127647a40a681730186199451c8551020618a451981c7146e1b0c36483270bb22be21b5cdf51a9e14ec1df862912350d9e04c8f2d0cde16ac316826b24b223bc2ca836a867f1a4c19b42d3a07e33ba0d5c1ab15d909d6518841f1bbd090651e8a3f067e29020d5caf50d8a2bda045c08b1bdd05ae48e8e3722ba1c041598a708117361c04280a901162fd4042808b02d62dfa0bfc3bd0a72246a0b5c043011602140d5817f02d60ff48a080a30e023a145c88ec7174905ae04d816b082e16ac84b88ef03ce1394883817f0a164504120827508aa177213ac417209e01c42159207094a0d82120c09b02d6105c2d5909711de441c0d5827508aa17820bfc08502d6022c0bf41df8bae41220d5c16b008645040458085247e42ec0d590ef06cd06ae042817f882e2ffc120917282d7022c04281ab05a605fc0ef8bff0cde209c5f7836f02d618545c883fd224105ae354866f005213842d5816b21ca0fd42be85770a0e125c1b68f6286df36fc13a881283bf010c227836f03be18548ae83fd849e2f020efc44f008616ac872824b03bd0dbe021914106dd05fe8a085ab02fe2ffc33784e1005200844088543094214b481886b1092d05fe021844f02fe010c1b7cdbf06cf028c1b3870085a706ac021808b010a18b491f80cd05a643bc5ff844f03bd0d9e5c88ba520c62f8a169c5ab0cde13840b583fd0052439c5e2857d0aee125c34e8f628357022c042809b217619bc5ff844f00860dbc5ec408b98aa0f1c042808b06ce06ac8a0824305a6105c20f84091e5a0084407840f04523bbc4328e068813102474184e309ca1104693440989c613942208cc885a7122420482d31e59102627184e50b561024227803d03bf14e444941ab8116021412181ab03be0b4e40782291b91077e2d5844b0cde1394271844c8357021412181ab05a6077a1b3c09b0b56022c20e8367082e425c883841f03ce138c27284551b423d646ef44558bfe3f621b3c44f0912079c27184e50b560d9c204c24b049e36fc22a8e0686cf079c27184e5007a16ac8ae8615081217743548366881315ac7ac84090452381a244c44f007a16ac244824b1b7e43949338f408913113c29c889488ab3d647a0441d8116026c33781e709ca138c169841d089b3914220cf592091107604d866f03bf107c01e8e191dfa093c8388e530e121d9c005874b01b2077a045d0bb0116450491f80fd123a1c047438cb5207e3422045d0bb1bea407c91f808a8813389c71b43fd8cde00a42d58f890c1a1ac42ca8811092d05ae337802b005216ac2ee86a30d3a475c24b408b81fa24743808e87011604b6229805b016e055418c408b9992022c66b40ff952a1b4c54b40cb892a1472045c8ff0842005c01083fc810b37bc6c380850152022c0268f731bcd022e0428065021a022c1e380cb01fe04b47b78427081e12542048efd049e1c2438388e10e76342409586290a7e05aa204cd191c3241442278f5c825b032c07f8085078e022c03280771ede109c2078495025a3bf4380876f1042113c29d900907f6349a096c3c7010a019404580cb01fe109c207849500860434096844f0a7604bc05087010ede402468c412d9ede0fec70240ff819602141e380ff025a353a1b0d249018104b6032842702123b04047827f043e18a475d40ff8eaa0212065c3c71ede032c04283c70116019463b8c29089e14ec213840f092a1cba065c3c7010a30e4032810d013616ac760842724c203fc85988ef04ea3f9c7e5408b86c202166f78cb5083a0f1c2d580850132415426d804d200a032c2299141223a) (ReplayFast.packedGroup 6 0x1a741bb8ee284e3006413290a501fe06dc3548d9f054e081a137cb4716ba1b2c5af42078d5200644428551162e0a8c3ed885d03df081c1fa83fc8373285c50a86c7143506de42984af1e11041e2ce9155082903fe30e8c7d1c9a407c60340eb95422a8c35f86c3153e12fc54a4047856a011c3a980ea808f29f41588a56803f006400f888b020e03fc1998046820f111427284e32146177207fc5010372141a023c55101fd007e0e58107008e0064150801f036e17742d785ad0aa2221c8b841b78af215fc0f785d10ea206dc225401f803208442f285e10afe09bc2a8801e84df16bc1bb91c0820f09942f085af0bca15e48c58551231d00ce39a8106803f451400f8e010fb600ca115c33f066a027422542118d761ad417e86430cf9011e13785e50af243940a780471f2d080624e88dc83fb15440fac1f50a1a2a7c3648aa283eb2a6c54b86c7152907b6228926c83cf0de494041cf8af208aa0e2c0990c9618043078988837b116c0de400d812a00320d6c09b09f5063630f924a82ef02548da4101870a393c22e8ccc81d70acc52840e58dca1b345414093809e0e547848f31065a021a019c03d006606aa01ecb1b16161b1458c4033855a1a92015cdd11b86094c627401980320f1a014c4170872280200fc39509de02a200cc01f1ede006200fc093003201ac01e804f039e16ac014801f0d461aa447783d70056041c1e983670baa17644548200803f00a4049801f003200f402781cf0b560f5c13783510afe13443a88f2d0056437c421883f106a1afc42340298052111c04c80eb007a006427a8093031900a62d5803d039e450400c80eb11de415400f84e509c6428c138804f1fae054c8ca401f89fe00660e2801f0cde04040158019005200f40e785ab01ca00cc36c841d092e15fc92b83d702ee0f4a019c5ab06a200cc8a581ac838b007c40881c5003e19bc01e80e5005245040e785ab092e10744358318838b00f400f866f01ca16ac25d835081cb007c3378029007a073c35180e48203007c3378029007a073c66f8f0d0afe039634e8496803f00f400f80e5020216ac1eb826f21ca06b60d685ab02020f5c1a8857f04de43940e78751064e3cb433c84ce835b1eb437983231cf2310a080c5ab0c5a099491f8cdf074615fc1ea8237064d0396049801f228200f40e785ab01d6039447789e91016208c1df8c9119d605846a640e5807a03ac0e7801f012616ac0808271031a1d4427285dd110e0bac07280710815039601e801f012603ac0809141039e16ac138818d0ea2139444382eb139207f426b84db0bba18541258185035a03940a991950a6e0f9c35688a1060a043c0e281e7077e287c5338a0d109627fa0f3cceb026211320e2ce2d1c5e022c235844f0f421dbc29081590376225460a41ad807a007c04980eb020245040e785ab04e206343a884e5110e0bac4e484d709b6111c2ee867506da12cc7168e2f0fb6022c798844f09461e843b781ad038a1ab42fe90bd0a3907161da85ff08820d020d6c37b21a2132425b8510831b450479681e713d2208c40583bf19d61bd4649813302a6201a080c03d2282073c2bf87511e5a079c4f4880b1086208c1df8c9306ae0d6c40d81f5102503ae01e81cf0b560d44354857f0ea212ec7964093807a156c66f401f807a16ac0e7801f0d461a7447787510ab2193a00fc5510202412401e8cdf0b560d4400f8ed303fa45040e785dd232a06d40d680930c8e190c24883391db60bac1e991c7060a184c1b780e5031a071425b851101d638ba0e2c3a701d703ac52e418d94c6281406c8a8e81d71b0c532834b14e5024e3a888a910e63cb200fc03d0202337c00f86f3228216ac1a8855105e2190c35183390126039422a87db24bd024e01e810119be45042d58351003e154437982f10d46190c19c84910cea0d0420783b30389007e01e810103fa337c8a085ab0aa2007c1c981ed03d2024c44f818d042243440e28fbd114246c200fc551020200f40fe91410b560d4419a82f10c861a8c24886b90a020bac79284470682007c54980eb01e207121a0c36d0fb62a6c53c86c515310bae33d82eb0ce90bc62a8803d0b560d440e787511e5a006401581ff05e222ac45181c483fb00f42d5835119be073c2f1853511de006401581fd0de63ef42364101a28200f40e785ab0afe12c4080826503ea176c2eb848d0ea23cb46e484b5107618a47164101820212c401e857f039e156c7698327238e1d442678f2c864f073c18d87511e5a00641934101896200f42bf9141039e16ac1a0826503de07d42ed85d7091a1d4479684b5020238021a0c4b1068200f40e7857f0ea23cb4015801905fa156c3798ec2868312c42a8803d0afe45040e787511e5a00a4010801900560cd44188813103e208c1a087da8ab700f42bf81cf0b563c3434e88ef0ea2428c2acc887005239c2258c03d0afe073c2a8814f0d521d442824375831a07120acc159198e35940ab8d2482b306ec64a8159190d072e25881cb0db61b8455241cb94fe1b4c54040338afe09bc0e785ab006617840e5837516420c9a29ac395096607ea25dc1b70ee612ea292c7d50f0a44bc3718aa68a3f0e5419881fa8a370eac8b042118de60e4c1238e790422184a289c2b514920aac15c8a5681ff144c07f451594f22a543678a9a8a27143455186c31541))) (q (q (ReplayFast.packedGroup 6 0x20ac0f68bff082e0f12047c7fb1cad00a61d682051c5e050c70d861d02762b542a8913715a21a7436892151599001e01780010032001c014808f1c5e18a41de82a9002a29f47688c471bc9023e0178019000e00a4717808f0c3a036c6308d17029a137a06dc02f000e3eac63b408f9c363eac63c40298296314a003c02f000200640038e2f01b618a41de8253002a377402290370e12238416082bf043e09fc014845103da20ac20b8bff0ace29f40d8808e81b738bc6ee8df901b62f2c0868dc681b7107c73787a31a0e1c0c0998ae680533f6472b4007805e000400c86a9029e001c3148ddd1bf2114406d8bff005203ac9034007829e1aa400c82f3005e345c7028e1b0c3a114406d8bd701fe14dc28284db2316001c12591d281ff053c30e92290aa22b4206dc0450d52107c0ca8f54819705a409f841f12622df2049c12f22ad021600c8df8805f00bc6f7404b80e2187429c845b0d5e1ea43d090a10fca1dbc2c789b5082a10f4065402f8096007c30e8001003200bc35d8473110a43ac0148173133e021400a8bc6810b116c01f841f227e15ac2ee404b8002006401786bb21d605cc4cf8047802a3762017c02f003d00a635d90eb02e6159a00fc0191bf900060008ded000200a400f80470096187c35783a50032052c71683bd010a43ac1be8b54810b2cbc4458b2a803f00046588001008e012c042801f01263142019c2530065024e142861f08b61abc1278efd222a00b43848701044e088447087e51d0e0afc0c685f31eea0ee42ae859302c61d0a00fc01f1b0502160008dda809700a40008dc4808f036c000c0290032007c0008047129e052c717804b0c3a371c1de8085198e328c5c7824d083e08a416089172089021630e8085210e2f2a042cda917da093411490cc8097392470d8dbb19b2300c314804b083e43ea023c001003e14e42278047129e052c049808519560ef430e84690f52238464d824d058208a45c440858296253c0a6861d089e14e414280ff08d21ea43d088e11d0e3dd477b815502120ef42ab82bf1732092c0424109929e2f0a07fd05d1729024e0148ca90052007c000804701fe253c30e85391af6024c5e040ff80523702049c44f08d20f7404a841f00b6131a023c001003e00a400c8cb90032253c023814d1b16378c07f86290a7215440498be705ca0ef459d87eb169103fe139820b1f621fba023ce0b1986365c0498bdc8003000463b8029003e000400c8e6b1b8e32cc228861d00320a146c2824f1dfa3fd438488e10bea0afc3ed86dd0d520a8459640338e7a40da000c01f0052006429c844f01fe00040198047021104f65b3888b1691042630e816e808f14e4227861d1fea063c14280150aae11a43d487a10fca3a1c0c689b51d463bdc2ae80610b261f2c398813d18ce053c1508abc80670064014801f01fe00cc60986af0c3a113c29c84690f421dbc5de8c1f0aa22d9c44291368067000400c8029003e03fc35785391952010c30e803280030064014801f01fe1abc30e844f0a72063c0dc8001181e011c1428469002a1ea43d08c450fca1dbc08440019936113c30e853908d21e843b78e870f521f943d18703002a1abc00c8047050a3a8c1ac89b50002092c2d290e50bbe2acc20c856b037a105c89f41b981fe1abc30e85391b1a30fc64e8045006700cc24140ff889e14e46c580ff0a72387c3148c7d036f010c2194195872e12147cb416f9fea3042084c4270379011e54a8aa30d7633a4445888521d6149c1c6823f14fa0d1452b8a27146e011c18983c3050e058c76f40ff9986306c3148ff4812702542278539012500a67d5802881270f7420f805b098e1192014c02918ea00a400c801f012631dc29c8c7d0c3a0652045ca2f123900a60148e5f0052335400f802900320bcc04580db0d5e024c716825903b6050c27382e502760b7456240db80323992045c01f1b0d00ce125923b02dd00a600c801f012600cc0458df5008a0bcc29c8d87019a036c0148e35036e337206dc41703b209642a8810908c60b3c28a408b8032007c019809305e603fc0458e2f1b0e0964735845110562ffa045c0450a72036c066901f01162e440dbc2590905036e22785390032036c0cac6af02dd036e5df917b105500ce6ee80331c99024e23986b5110a45f2019c61d00531abc0148aa2805f18748a3402991161ad444290eb0c86072c19882de803f02b400f802f006600a400c88850126217c00c81f509f213f40dc810714c2036c5464093803e00bc0198019110a1022019c03310a6024a019c04f0bb6451478483950065041e1308dee805f007c0148019054222140ca85db0032221408386a90812214c7848395005e0c0417e832d0aa20d741ba41958d461aa40ca851f0812217c76981fa832b1aa415181070812214c1ca851304823802014c9bd003e00a418b8019110a07f2083c31703f900a600f86a30d52099400c8885214a06dc0f785df089216b408382071cea00a40ca410784ca177c2d68449214a1a8c354869d003203fc1038233046e39d4014826f0862041c42e8fe48053105c014840d093e199a103c2d903f60a9c42e41ef803209940db86a9110a0a8c1388e2d040e0b64177834309fa2c5c5a581ee840f00640db8885054e081c2a88b4a84e30a8c00c8265036e429407f827105b208dc10342a38d52) (ReplayFast.packedGroup 6 0x3ecc280814f0ee109be7f189eb052e026c74c85290c2508d60de8461003206d48a48c7b1832016c63b8c390c46476a0dac46100323d3c21090490aa2005c02b859908223b842ca8b710b0e110c3d981b502063ffc1a3896e82ef053c2b2416581361384145844b0a8612841c740db8a8642fa002cddf037205dc00240d9886a113c32f8d3a814b02a471940a3a09e105c54e82d4800b00140dc401384b247ba002d149000a005466881bd00b609bc00980939e42353a009d0ff002a3a0c6964005800a004c2478f4f084241243b4801b002e3dfc04980a319ba15ac01c80a504ba327c6478325190217ac65140a5a0062472051d0490ad63d3c00b84210ed243fc06c812f193e029466e40938126028c735805b08423d3c00b848f1efe006c3b490490072088406d8325037604bc78d40db81b624743808e872216354a051c09308423d3c00b90490ed243fc06c80db123a1c0474280a281b7097412f8da2812741242b584210ed216dc2d386191f26097412f80931b0a016c8ed890281273d3c00b84210ed2412487f80d919e63a0c71740138442123c7a7842120921da400d80171efe15ac0498c1b182e303c2d38619002630344cd908b1816096c1928c148027169c2108769181e41242b58f4f002e43fc06c8c0b182a096c8f387d30fae3dc43a480130469024e6298421091e3d3c7bf80170036412404980db064a0c7206dc09300b6036c6348c3b0a760c9a06dc05b0c320bba049cf4f002e412421090ff01b2024c63484c11855024e8248f4f002e108406c90ff0ad61da49008c2923ce214481f40799e9e108482485511efe0cb2002c0930c2a001403c802281b3053c2a8833080f345d48bc857d1e9e10847bf8eca800b024c7a78421209200dc02b8f7f000a38cc63d8cdb1b0e016c12c8e691d06069c69e90ff1ae900162b5861504420cb429b855105d602d46c384070b3e096438487010e0e224c3a58e870e76435c13f8005043e01e416f83b711e2353a002c2e5000902d630a846101b231da049c22101b6059405a848f1e9e1084824801b002e3dfc63d8325012614dc198812706650cc68c09196864b139c0a4911f023e3ea41d5818b01ea1a842b08412816b3d3c2109049016a498a0b2c2210d52123c7a784212092498c89880371efe15f42bb832d02ca14dc0939157063b30e4614899b18ed036e06d8c57066e43fc6af833281b7088406d8039091e3d3c210904919da3dfc19685370aa2455c1928f3a81b7036c2478f4f084241246768f7f0afa15dc17a832d0aa2054c0b28ee30baa0c74175432d8aee15f42478fc71eb1036e27390ff091e3d3c824801b065a0cc42788507024e30e46338c7701b63062198c3311529024e01c8092816b005c8c080b4866f34f47348e8319b50cce6ba8e69216e336a198c5d5243d0cb629f8539186d0c9e07d81371e550c9601c80fd09050c4e0d9861d005d0bce21091d0806b108401a42b58d220ad2178c0fb10dd08ae19b869104550bbe8ed8c3883a32da46964035a20e01c404d80550f02031405581d1006a1fea175c46101b238ba03ac42111fe276461280751d790b7603884a509420d8216cce3d22b23912167c26b01623a5c6ee42c1a17638f215ac69308950ace7a688511ee90ac690483db1449046e30d8786806b046c01a423b8e1e121411d4221889e0882156c47d0a010a9e2b9920e8547006472d40a39a7e3b1c735405f84ae017c05142719d123dd2028c21100a109be00a8e5484c31f046e58c56842318f400c863a80a30fec028826100033dbc0004033877a00ca028c05104223714028c26f00a209c2137c26104de006408382a284df09bc138805119a909be059826100320a84137427184c200640008ef504e218a4151c0150542295c65782851bd509c613080011dea00641508cb104df37cc142861f14ad09861fd894f1b9237ec137826118d909be1308def008e3dbc6ee804124b9098662a8def008a497411fd1c9037108de29c90188467188472d42279ede383a02fc70900be1c02110c4531f190386035842c801f003c0704211802a383a105c41f00d1082609d8e2280bf23843f28e8700bd081e01f90ae840b03e40fec53b065d076e29d81da83f7005466840b7837602da0f7c1311259009e2d3802683b70f846ff417387ba05cc5ca41cb87ba05cc3fe400d839600320ecc0151cb1072e40085191ee906f600a8c4e837300546f341b1848628aa0cac243146d05de2108fd920923afc883405f84ae186c2d3828508be1f7475c8ea31002252c7ba90dd0be2082484d805f073e1d0a0b9c71702ed05be6d882e51c55058e58f86bf1639036600f86af0a72187400c80d9110a2a8a06cc61d00322a5406c8aa31116072a06cc211072a133425f8b41155a03645b0413f827204ca08ec03f023904ce0228348823b107c89f4109a30a21a482840ff96262aec1b984fd023a2c0c593834b161103ae24a858f0825036e0af910b1e520c92065c4730d6a1a34225408f803235da025c137064900be03886af089e14e43d0804b21421dbc13f858f133e405c20a402996da411a003cb6d08d100060178e5f005e000400c8007027e0814617802918c20fdc6358629019615447da8485204500a6000800700321d041f68205185e00bc717801b02d200a43148253002a023c2288ddd008a)) (q (ReplayFast.packedGroup 6 0x9ac058811f1f520eac11540b58ae61dfa051cfa50a8e454c037877a80e73dac1b040239b9200142308073016a008c051801904d63eac7ad80af1a9e005c093880d0e4e14fc82387ab0e7e03040aa8e8e81cf139c0a38f6d04461412051c00500e6028c05a40d9a412171a051c0230f02005420f81b51bd1008e800809b217601c47ec87fb1b5a3cfc147802304d63eac05780e7030e03d44f08ebd0c0a041422540239fb20a3c8008f3f00e236b43fd90bb0f0203fc0c780d9030e03bc07a89e11d7a008c09f8e6c804701c46d687fb030e0c0417680f520b20cd47ec80a31c6609041638023156904fe90480fb140503fe7ec828f20023cfc0388dad0ff642ec3c0803f083e118406c80ff030e41641808d51048a482431982e11aa6092c88840ff829a32940818551058a071a073cfd9051e0366038809b045d02d6039800508c2039c00c80ff01b202d4393853f208e1e8c38188d9037902d606c80ff08c2006405a813f0a7e0564014413f883e0c4c09f81b31c5e1e8c1348eec82b3113c73540b581b203fc230801918fa118400c83f70a7e411c05a810f805e31da06cc0ff08c2006420f83e901b2353c62a80150862043c72b853908f1043e20f846100321c9c30e846710561e8c125870307161c64354869d110a30bc19c8a8b14d20d343578e2e81cb0a4c7f040d981fe118400c809b18aa032c06c8d7708c2006407f8c550136032c06c841f02b239ba06cc41f1fba461c3fd83cf021615440aa81c7024e1c6438187a3021e036482380e508cd043e8a1871881ff118400c809b09c2112c408821c81cf001407f8dfa80e732d4087800500e6039c20f803f01f614fc82f40e79f56353a039c05b00e6043c002841f01ce47cc734816304c606b20b1c05b083e47cc0b1805321b23d4c69b416380b6107c8f9803f01f60bdc7a9905f0df214dc37883ef090a1e7469c819119f1039e039810f000a039c6a7826304ce00fc20f814d02c6048c2a883ef090a142434b81d11c66075467d84c11b71075671982e503d604c468541d184c63ab46c340e7821e32946a7407381ce043c0ea809903a200540eb80c500e607ea0ebc09119a507460ea85e7012207ea073c461000a043c0ea841f002a039c00c826b03a2150c0488d4f1ea6075c69741d183aa07446a741d78fee13840a380b112ae3d5a0e8c0fb0c3a0772073c005021e075404c81d101ce03140398d4f002a107c7a98d2c80e7150c27088b10fea01cc06d40e7802a075420f80911a9e39740c88f531b62039c69741d1802a07542f381d1012237a20eacfab20020e6a0e8c61908a2107c88087a11d0e223c02d820703ba3f344fc80e3062a0a2414388c4836b11842c841ad9b0e0646229841f0ae63ab460e87890f1a3a1c3d28d0e82c7114c01f841f0f1a1bc43d292050415056630e802f1a99043e002841f244103fe7dd8c54800b00146e440e7828e312a048c16301fd00d612f81d4800b2f34002803501ce024402340c58132196430585430b62221c3ce409188c200640ec810f0f0230b42b589491a9e005402a84d5013202446688a7b13d63b3402c8b9702aa48f41258127035a031420b8dd301f6101437c86fd109e1cec0d183b706d60db42e284f70539043e02a8461003213542478c2d02b2139c0a385071896084a073c005204e377a01ac005006a011c68f81d91d9a092c00a90f7082e30b472d856b205d024617a84930ce100d60028091013201c47ec828f006a400479f80e7021e08bc13a40e78122001401a90011e7e039c16e80a31bc5039e7ec828f00e236b48c3814d079e040c0734091800a0244023801519a246640acc9491a9e00540e84091800a409c0488e4d021e0564664814702c6359c0c88e870f4206ca0c8c45113f2442c0aa82cf1c8d056608780ff04e9043e7d58de08123409c6648de30122016c30c815902c6043c6a44163828e085c250854322fe3fb47b48f6482b3024422980ff02b227e474387a104324252087d1db1bb903fe04c84a109c20c6406d844b10060ecc24d8183060e2162048c09920021544490814d0246005c0488ddd09423e8c06d8f57045e10542458597069d024668084c11b9d0016002801501220b040da4091800a08d40da81b904de0a5c04d8461003201c4210899f0822425c087829b0122123c824876909ce161c5b88e991326141c88f85f70c06049c71982db04fa075c07f81630d821b1c591409188c2006421090970136123c824876909ce15ac2c38e990a0e447c2d2812701222b9c38488c905bd043e210904f094a125414b899f02aa01c4208910308c200640c382fd0322123c8248769021e2dc426c853705e235cc675844f12b5064614b899f0842413c2529103030e146c17e922302aa425c038841108c2006424790490ed215ac0878f030b0e2dc426c853705160b5448e87091192064421b82df8c4617020c8c19112390b56125838701210a2e6758903051610d432f428b923a1c0c3d1862308d109be2308019217609ba0dacddf046a005400281b50516353c668801508c2006472c805b002a0b5416f825d1b0e1da48fa8de485bf005448e87012466395216ac45309c2150c49e812703222b9a145c1b5229232d402d80931be906d60da81b8846b00146368235217606f2137ca7b002e030c247855107fe241c13784450b66) (ReplayFast.packedGroup 6 0x353c07c802303fa37d2030c00b0372012c030813f000a01ac2138f2701f2063c03c8219065e3912082c2051e4d018600581b900f2359c1c48004801706e40058461000a01440258d871aae3f143818f6f0f46188c84f8e18801706e4025810508a6019c0228005002a01dc9048d8704ba3f1438487010e963a1c3b78d4f2172008c6fa8edd02be14ec0058061205639fc0f2830f04621d34772839d0a46148423d8498820b041409f804b1b0e010c03c81211c890416025809f00f20c82075c4e7026503862f780eb0a45012e002846102b2412c65a8105027e056462a816f0c4637d484f87ab0e7e14ec070826d0096374c0af81371309012e0af804b1c01041609f815918aa0014230816f01b903866c38461000a05bc028904b0c4637d4082909f0f461bc41f984850f421dbc427853b002a113c904804d0436171c34b9169030a06546688c89237e03820b7c78102de01e41ed819102fd065603c815f05610646002804d09aa374c6c39209000a0b946a78303082e092452f417f82de35c400284612096335c03c8167030a338c158416f929e00120b5c13f18ed0596002807908c20aa40288d6682c701e4636415980f2377a09fc0051ede06e2099c1470a09011e03c8046825b096c153410588c2001406ec0511a9d01e61fd8004805f370c6e8828521b5008e7b78004801b3a1c0064005979a008c00a80dd1c7a008c002802f00f204cc01c825701ba189c664848306a6008c0028079026627bc3808e87005e03740968cc8805f01e40118005026600e406e802f24ba3912017c1050046037472681330072008c002807904ae037401790b4820b3f648dd860901b503760dc80dd0046001403c85b7020904ce62a80dd8372409c06e4071a13e3912017c0710046001400a8079005e0b6208fc017056d00be2288627005e08da03cc0790371038e276844a80f3058c08f8079204e04ca03cc11f02663b1408f80e302660594011800508c200640ac8b81177e300c77e87030f4604fc2308019213e01e45d84159823e038c09984610046001415480190c4205ac14282a102b2295c0ef8a3a82d704cc230801902ca08840118005170e2e3c5bb8ff50a7601e45c2416588c2008c00282a900321384150813302ca33b45e88b89050a205c8b7416588c200645e88023000a0564230801902660aa415084e10c422e44142881714ae28ec2e68e9882c7047c602415996f6093c5d9413f804600143108c068267008c5e241059d8a041208fcdfb0046001415480e308c2006415080dd084210e46ea8243145a047665a810f850a37f2071c0e31bf504161548a2904f237540d840e38046001415480dd08c2006417940dd8046377a014c2a91baa0652011cbcd0046037401480e281ff051c27392371ed9038e31481dd01f6353a014c02301ba03fc014814d08a6107c31484670f423a1c4fc815500b61e9443081dd01f2081c114821f007e43f41f8856b2112121404a83dd0aa207043ce850901c6014c42f81ff0392034a071c2d31b0900a601180dd005218a40ee8453083e119c3d08e8713f2038c103805b206a0a0c3d28861045a089411490fd211200fc1f8809507ba04142b6897301a504160828c7a81ff008c06e810521fa422424284530052107c7d180ff0c4e119c3d08e8713f2055418c81bc81ff43f484484851f46041400a80ff18e5041602d8453007e107c08f816a81ff43f484484851f460c640aa900d0e1e31ec381811f12390376014846100460aa434740a3a0a2055c1384085826a04ca015c3d706c500a65e684610032107c0118015005200ac06e8d4f010a028c07f826d101236c43c880fb045241da07fc0a3010a00ac011802901ba353c00a841f08c2006471580ad1b6205bc114824d03c2433c2308019002a08ca051c0850056008c01480dd1a9e00fc20f84510c423d5408e84850ad60da405680a281bb06f42308019002a396c0a68f0f002a0aa401f841f08a2188408e8f550ad612141b48fa301ba37446c08de5045205fa051c41f208a1ea447080151ba221046c0402b814600ac0119087196900ae20f8023208a188401f84511eaa121408e856b005200ac1b480fe8057008c04280ad005502062c181a28057107c822802b0496329415d87a510c21e8c1b2841f08c200640408d4319de3d7c0b28d84810308a4126808101f6351a015c41f005503fe230801902ca043a051c461003d02160148c548057188422880ad1fb2375413f8ae48053008c00a8461003200a401580851cb500ae0148023002a118400c80a31bd6092c04f80150552107c82287a307161aa401540a3804603fc0518d4e81ff247438187a3083e4762051c0230052118400c80a30e4e18a441540a38046118400c82a9014500a60118461003200a4042813f083e00fc48e87011d0e1c14430810501fe021601f841f208a421c0f687a30496094c1c586a9195500a601184610032056404281651bf2113c0b180291a9d058e01f841f08c200642a886291eaa121484982fa805314ec014408582b2008c230801902ca18a4415844f01090566011803f083e118400c8621208a07b43d1824b04a60e2c354802f02ca38ba09fccb9023f00fc20f8453023e40a410387a105563aba08fc2af05721c344dc4105a3de083486b40ff88c2006466e408588c20212058c14709ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1854125920912b20fc42d2878f0f12112c464879309ca036491a86970b1e14242b48886846300fc20d87c91aad07be2a7809d226e3ed420086630af5005610e800b0176021420d803f0f9201c409190010f02066c00a8ead022207bc3c4422f88021e742d9857a843b08745e64227829a08969098d868447152c0a6839b084a20da110cf211be9087e7908084843b2bf403c421b8802052421241d1819204a42b840f781ee0742010c4231dae008417180db09c2192a10cc55520fd031e2448355018d085e8e084d70895085626080d083c3482404741d5929e02f20e3c1d5038d060e27090650a5e1acc30181e10305084e3178474841b16ac04c844b09e6077a105c135025230aa0f6c2a903d90826173811083db09ec0f68a40840f1d746de42058016021412b81a68407066c1368022840309b40cd41ff80723c720dcc3bb0371055e30d828504aa27543ac884f162900363cc800c81ef055c07b41fd80a2058a0f8c28503e107ee1298d9883f300e403441f19baa28b2006c45f001900a603b8028816f117405b41d78a7a075a0f6c2a904c107ae274820083cb0bfc8c441e1860a080a0efd09d00310776315801883b7179c1f241d98b4e31620ebc61f0dcd00c60188bc683ab03e40aa80391f4d07460dd816a8393375492241c180be392a0dec2f50cda19cc8b441b9867a063c0ab8a1d07a2294207bc15f01ed06de05e8b69022106d62a28f56836708a473341b1842a2c52013c61b004d003e12d82e5001e0792002c0050a5d033e5ca87150fca05cc28b88008003000406741ad80020e920d1c0012321066e0008e2c833300046b7419580022fea0c8c0011be105fe0008e0282df000470b416b800235aa0b2c00117ed058e0008bea82bb000471c41598002358a09fc0011c8504ce0008bfc82430004691411180023412082c0011a6903f60008cf681ef000469840e180022e8206ec0011a5503460008d14817b00045e440bb80023712047c0011bb502160008dec80f300046f740718002352a035c0011be5013e0008bf2809b00047284045800231ba021c001175900be0008bd4804700046d3401f80022ee200ac0011b05004e0008db48017000463a4007975209b45d34005a4fa14b2000c01f000e00042308005055201446a7808502b100062308005000204340288d57002a383c7b783131c31001e002800118aa469c0dc4001996a00040028461005e01ac01184271e4e03e47b78013000e010c005401388c2001400982a900a2001c03840138016004c0178005000201ac2308023084e3c9c07c8f6f000e010e00c853f065e39aa009c00700020014009806b084e3a44230800b0032010c0024013802a001c230800b003201e471f8e110026353a021c0511ab100be005801508c20a8c003c02f002a001400381db1b6d001e6e4861d005e14fc0218453000d00be6a7800b08c20014028800104ca08e402791f1082e326430e902900b225ec3d08f1505ad008e00080d10015004e000800b000a08e413284610032013c9208c99124e15fc2b5802503f247c420b8589039e01642298551225a22a40f882d7137617543a8827f02aa140411d80bc80130efc41e400188c2002c00c8dfd0c3a007c0098001002a114c004802f008a013401180f707323862026c009005e01140098001002a114c002804d03b60f646c0404d802a00146c78f6f0732364a017c0090026000403c802f00463702017c001002a01e40028da51b1a3dbc07040098002114c0058005005e0a140ed8d87011e013488e80bb001238ba05dc00b000a023c026911d0002361c01780151ede38a4142845300130eec12690db01761d643ab88e10df63a1c3d48ea308d200240cc823c811f000401781db02d500be0098001002a114c00280dd18c603dc017806b084e023c6e3402f80160014026911d002a3834017909e81ef089c00240e183b636a2011c1b71dfa093c384870111c23a1c011402f8f52238401740dd802635ea00fc461003e002a009c0130002010c0dc80051ede011422983991be9010e00282cb0015004e0058461003201e46f18001002603742298043002a01e40028dd91ede0e646ee40dd800200542298079000a36940358f6f084e36a4047c53b02be427c35787a90f421f943b78061897a0382009c005011e002a000cd4f0026185403c8461000a005400580190c3a000472d401380c2004c230800500a2010489680b3019a105c07b8df501fa0442009c07908c200140288041225a005404f845301ba004c8ab81271842270c104401380f211840028051225a0d4c03c8461000a014400a8f6f01ee388c20b801281bb01e46bf408fa00a058a038c08f001501866a7800b000a118416580508097055c78d400b801637ea023c54b1ff1002e0258061008e0014230904b001601c47b788d919ae1c0c227815c80e30054023800508c2412c0058cd080c30014025804700c21184825800b192d0186002846100ce0142023c04b00c2037400280471ede189c03c88d90e061e8c03840dd82ca018603c800508c20184086848680c301e4664800b80960014229800b02b2011444180610a7608fa030c0050552118406e4023850a3dd40cd82be8017012c0028461037201ac005802300a2355c7b78427020a3862011c00b0372012c030800500d6046420b80671e4e) (ReplayFast.packedGroup 6 0x10403183fb178d010603f8069009601e4020911907f601147908e2f04b22eea022c3fb034e2f2a020c0790096010427381490a9e24f2020c04508be010403f806900963c841fd8ba280ff01a402d822080d3012c8fd80788097377c0258dc900d2018c7908079016603346fa8db30b7d01a61f4801500f2153c03480b3019a105c83d807880d339540ed8e5a8097012c1f48015021d012e02588d90e023a1c4f283e9002a396a025c8d90e023a1c7ba815501461ff44a58285172a117c46c87090fca01e45e38de51a0610bc2a484ed0ebe027407185310c2a16948b54041826a0104025402d805a01e202fc015027d011606b8dfc806b035c735402d8aaa00b4238403181ae3932016c429005a108c71e84170062010401a812f1a4e028474187011fe6391201ac02d00fe010400a8e4d0382381c2118e3d08b2155472584170062050c02280691c4a1c0c01a4045879a017c0a0816d008a117c22e8e4880bf00543178f46805b01fc018855300be105c05980cd07d200547368e1f005a108c72d405f882e02cc066809508be017c1428e1d08461ef470780b9011a136c8d0407f80fe00c420b845f0272017c14280b3019a372209cc07f084610a42aa84171d5200c40208e3d1c0e2e540e489350e220c343cb900b0b1e073c0cb8e25027607ea03fc42901ae105c03f925b1c9901fe211842901ae393406b84170062387c0598e5b08b2047402fc0411372229c8ee870e8067035c5f3403180f222fc018896308522fba018c0b302b600c40338033019a457c0ca4033816600c40668031082e00cc31890f28067056c05e403182b62f6409c804100be04e4142815b08be05ac01880bd0aaa108c871861500662f0c0c187190e121c043f28e871d3601645b18ed70b1e06345e540318272056c018816b0272056c05e8bc700fe15540b28183913204ba0b5c15b179d05967f8894a82b722fc03c413982720fa400a88bf00d504e61f48015180d0406028813281d33b448e240dd8c360afc362896c81af005406b91ab00f1035e00a80d723f601c409c801903220374074815b0202059412b820882cb03440ff802e8273035c0b5801481bb01c4074810101ae00540b28138809f013c5b480dc8203035c00a91fb020105ae8a4804c8273066c09c84ed013a00542a19149091e3d2c3058eb10ca60d7c334804103460fe405384170e021c14809886105ee013a0b2c4ed0a86052449e415b802a035c03c84290c5e1d7a080c01901ae00542478f4b001602648cd90610c161dc206bc01501ae03de214912281af01c404280d701d2057c22e8135188202f2074c3fb0029035e00a80d7084243dc00540d7802a0fec005805521ee466420b8219002a037c02a84d5033603dc06b89f90e2221840748101021713040b54101836e0052074c2f719d5037e027804301c207440b240d9917e014206bc0b308b20402069c0d700310056069801481af15240ef40d3803203162a781de8127484417b4045838e070a00ac0151bbd00860919001024213040cd40159bf6011400a8093043a008414a828d1bcd02de20b907a8127087402280150126152c033803f00b602dc05d804d20f20a4418c8701025e04440aa8e871d0a1e2a049c50b00b6179c038808b1b3a013420b80db184a05c4301917e808b0054022822318a9011600a8045043a008428585e70126022c6a740938a9231c46b48837018a0264109860b0b6234b470788870fbe466c7144045802a087402280930446002a049c0b30016150c2508837018a060a022c0771402034c04982230089024e2a5803f0126002a069c0771402016c0698e871d0a035c6a780451ab6031406e40d780ee280426540d38dee0bdc03840b7883600b43de80b909c21c0c37890130e321edc37b80d706fd024e2708fa3202633c2045c41b08b200fc07d82f71f4e1be437b815b0de23a1c3c983f107de27947fd92350ada1f3a00ac08b043a005405b80931bea3a0c0f78d08812700b404990811ca9024e02d8092816f022c10e8015016e1dac0698e831c31034e3b581ef1a3102de04580150166034c05b8e1881a7022c10e801500b602cc7908d57016f18bc066841708dd022e00a809f043a00fc02d80b720f2095c381802d009a0814042807108ba3a0c0458551022205540a1900703f206fc0e183a1082e042c868402d807e41e438288610e021e4c743825700b602540168f7d1ff60a0c14080e907ba095c20d8d790e4a3aac3b380d3045a309a05bc0b700e2019c05d40b780b6087a00ac079043a005405980d90462078c05b8d710a9e08bc69b818519c61f7c06f81291ea638bc1f5826d02a20f6c55741e392c608d420b81e31b0d02de02d854f045e02dc387836504663d7c6a7423383ee33aa118d08118e1036603c821d002a106c74f823101b2153c6c3822f046a34dc7a98d7081b33a7c20d803f01b21f246c382350a9e08ca11ac14d242508ce1178cea846331dc20d803f01b21f2461c81ef1851086605980ab1eda3acc0a880f7030a43840008a1e83ef03ec0af910b1e5206a206cc41b08b200fc064903f02c215c4387906d1f4d005610e801500f21d8c70c8c6301b2086470740d980b6383c18880b70e1e0d946ab8f5f1a31005610e80150ec6386420d8459007e318c04c82310aa605344b189211fb63294909801d03ee)) (q (ReplayFast.packedGroup 6 0x146ab8079003e006c6d984e10a86024c5ec401b80f2006c016401f803e00842708543005a026400080d70b6e0134800907b0896009e01184ab008a3cf2011c0cd089500862a1802d0132035c25080db0cb2028c1c7401f817600b406b80b3000a0244707400f827e406c1fd919900fd00360009243044900268e58e4c800f0034016850b000216dc059800f00420fa40038781001206140dd82b08013153c00f4007800e008c0078d56800f008c00080090b4e00841ee800f005a11742db80950c360a1435789b500c61f84427876d1e9a06c426e8ceb02ce001a011c0010012008400680d70166008c14287fd03961c543f288010a9e0a840344023801a153c01680231e2214f400486af02be003c28580d70166009c075888515be2b4c58888750fe62d3c0ce8aaa804f00b40118f110002008422e80090b4e0f7421f815f001e026428580d7016606145ce8adf01c61ad4239868d20aa344a011c009001e0034016815107ae153c01140098042003c006802d0a1602cc015815f004e153c29e802f21523c440b390e102a20022017c0d7001a00b45ee805b01f6038c7958e1102520c4468d40278056057c0138021001e00b4285800101ae02cc01783d7077e01040fb86251e222efc05a8032805f00ac01680d702a23c440fb8bd0804f009c015c00f0119009e007802d04da0f5c1df800d0a9e14f453c40238a16000406b83bf00563804357869b0a7a2d3c4428b4c804300340168021239600c2010c00d005a003c2a791cb03b6352200fd00101cd006e8e58dc0801f00b44a4801b006200b411a8d87003600b4006800101ae16dc007861512c6105c75686350f1e4004464812d1bad003e007802d001a248401b814d0aa611740008477082e3ba4756401b805a0034652824b029a154c22e80010b4e006c00f80130c2a11d2009c0010ae60f7404a80130f99007e113802c803700b44a48dde801f00b40068ca50496248401b8235129e25248af800e802712142e08ed507e5003e00080d7180e1a9c5f7400d801a01c406b806b005a003c000802107ba11742d3843f02ce0442007c013017a035c035800f001a01c2007c0010b4e008402483dd005a117407d87c92216038c21f84170e1e1c4c37d87470e76003c0cd84d5002e442c38987bb0e2a1f940af845d000214f4357861700c20132007c15f004201241f4802d000204dc0d285370222051c3ce8c4b090a07840078d86802700b4006800101ae004c7b680ab02a2066c00d8215098204140ab8cea8037000406b81330086055c0174013801a0084016800101ae014c0098133008600bc00f815f0565004e0168053001a008402480d700b6006c0b78199002603ec0d9910a8037016c0168053000200841ee85a71e46006c068924301f9006e016801b001a02cc010850b01ae051c07f8fa901c20eac0c580f501760004067828514a50086006802d0a16000401080270176014402f81012486048401180531ed9014602a8218804f0084006802d0a16009c02f8159005605fa010c00d005a142c010808f004f01541fd8f4f2332037a010c03b005a003428580210f92105c87b808e8043056402a84d5033646640858cea801b00b401381d5001a02ec4a48020801b00b401381d500b6003400080d707ba01440b78b7301a10146016800d2002066c088800107ba117406b8161026232342d3806a804f003401386af00a104060009243005a137426081730405014600082a910021f9c38b8050804f00042db80d70a820aa4006802d0202041402d903f0e1e1c44260884f0de221840cd826d002609448ef8aeb082e43dc09f400d805a035c08e8123017615447da9137090a1a5c03580d9000216dc06b85410b4e1abc0138063001a080400f4123824600b208ed0ff011d003600080d704aa01ac0008fd1001a1f4a034c50f14a901060a38185143d005622285ad0b5e172c8c740019bf600040e6802d1bf6423c034818f07ae00b46fd908f00d20efc05980150542294400a8040816332942eb8fda813b46542e988ee80d3353c0168dfb016604d40e9809d0bce01a47d582a1048637240e981f1179902760348dfb000200b406b854f211e354c5e88dd701ce001404e40159bf600b41068b97002901a6016894f1a9d00ae3fe828502390006034813503220004015814b033500ae06b806b016202ec000894f049a02f4114861f2199000603881390162035c0e9818f211e066c09d81bd000205bc1dd82e500550006059818f211e035c15081ad07ae0004528413b8162423c09d819a827304e40a8819b028e02c409dc0b301ae0a8403581ad017606e40884139829a353a058cfab00e2035c035845f200a02c47838147017a3d4408840b18e1e1bec84790050162066c05e8113022104d66c384030059047630f87130f761c543f2845f0d5e14f40af84bd1369024e20d8092800b13842a490c5029a3e8c0da84ab0009043e357853d169d038e024841b0f9103861d78f7b054903361c780a30a5902e685382ed06360b82051c4eb0d16112a04ece6b01ae1304686408d81ae35da028c285172a3dd477b80e100a206ea03fc19902662da4082404f809e353a016c02d18a901a6016800a80c7016c142903a8097108c61240458cc61f8a020c0b3023a3722016c02d210201e2016c041005a353a020c07f0096) (ReplayFast.packedGroup 6 0xac00d8f5b04d6446c018404180a6000403c80330a1631543c0804b0c623aa4015801b1eb609ac018c031067a005c10b80b901824164020404b8002315403c807f011611d402f8075024e0554048804b002e3acc1338e3324a6000403f810d179a1e040648f330e521c746c381131aa1012e029800100f201d402f878100fe00cc7608dad058e0b34025900124a6011c02680a4812300cc69e408b8a9e01e2042d10900f101fe03c807f2356000403c807f24a6021403c807f0ed6076413f8005006631b461483dd012e31f41748c76810b000403c807f011a022c760801700da024404a809305a23acc04281931b0e096c633814f21610256000807f011a079405f4093800201e403f82d70496494c042c00101223f6403f80931222319c03c807f01161dac00286150d3631f42d38fd1010a1f4a049c0790aaa01fa048c00100fe02340f28102811b0394000408b80f23f6c03fc07f18a902160198c7718521bac638407f80fe2bba026c2ed24d63cf4038404780a6000433184f70d560134023407f80f24424000805f024e00cc0868bcd200234246a78dd304b6044c172871f0efa2c32038c3011e6d0186000810d22ee2f32019c07922460004038806900c207942a7821300661aec184840102920f247d984c30a4901c62a78053039a084c88480710cc61f8c20040718002084c01980610d76448c214841700fe01c430a8085131205a4045808d187231f463b869b0a7a2daa046c00100e2097c0868bcd0072139c20085050b4a049c34d88ec811701c463381191c49021689182130066018435d8429082e01fc03881cd058e0b340428c670232487c90b84c3161d02160008043059a0b1c109803300c21aec05483950a4901fe00081451e7d01d600080c11312005c1638eb280e7169c6fe4071839a37ea019c0010a9200ca034c00100da05e4060406398ee35c472289fd1ca90186000829302f6262202fc00101564944057403780be359a017c053000213b40be854521a6196477f895f0c0e16c4826802f006d017e08c8d7480b700146a7405582ee0002029c09b0001014612b8e80809f3cd462d404d8c861912025c2b50675012653c90e11425011e04d844a808b153c8c74043845605ec1d48988808302bc27e80a8800b0014000403791d611f47b2403585860ab2002cab700f200147c7809b0cde045c001808f02ea152c0f5809b09c21ffc01a8607023d00d604d84e1091e263c4c9866907fd0026004821115c5004e00986dd0da22bea019c125075a196a018cf071eb606bc5da402f829208aa00cc6b703020062016c235234900ae03c9105085245b4766401f8036015488e801b03363b3400f819b0312006a010c3b106f5007e2eb91048037006c6e985af04e61a7c2f180ad0c91006e00d908f0335006e0e68afd0002423c056801f003624947ed893b194a258c2a9814d002e07741218fbf0bb23b0406a850901d2130c44b401b818a0004056908f01aa090c1eb801f1c5e3cfc04c801b0042112c0138017015613dc27981ab0a7a3572013c0731d81008606a824307ae153c222847108ea172c9418896803f000484780ad013219bc41b90c322361514270907b0b96090c280802307ae035425689a70a56225a00dcfbf0d7a00661d8898880272bcc3618af08023191c326400f81361962006c01108760452000c0011969002608380190322189405d40078bce0f04357853d027900160ba91eb0a9a43148a986550a660a7c8e284b9008d0006016800f239600140048e25001e0004003801b001a490c8e5800904da35fa006c00d001e36cc8e580091789003e0028009001a13842a1819b02a224f404740058012003400d82a9001e0014009901b03f9004e002800f0012001c006801b0002035c00983fb00ea4664027811b0085004e00d800102c605647b7811b02b900160078009000e003400d800101ae02cc8e58db3000a2eac048811b17d1003e004801b000e0a14000861b001a035c5ca871511c2275400791cb000a359a007c01b0002001c30d8285172a1c5447089d500e20034004901b011d002600d8007050a000430d85a708be002412a800f172a1c3c38a884f11c21f9406e85c2801f001c0048027001a035c03c80051b662eba004c00d0002035c03c80051b66006c003861b0b4e117c2a180091b0e094492191b31e9a004c20b87d3028e0544743817112962f82004c00d000201e400d80070c36169c270854304da00245ca83e300c61c442c786ad0f2e012c29684951ff638a2004c26d001a36cc5f1400781ae001c004800d01ae003a003c0d700d6003406b80051aee003406b80050166007c0488001000e035c0458e5a803f003406b89dc801b001c06b8df9001a006c003800108be169c30d80212396153c00f8e2f02a209b47888bbb17da0944009401f8042472c006801b0552001c000801f17da036483a8d65023638ea00fc01b000209540158027003d00ae010854f0036000430d85a708be0034003894f029a08d40098bba804f006c0ab8000801b006c01582850002001c0138e2f0c362e5438a88e113aa007c0a6800c8057001c01a4027800e035c6fc826d0036001c00092431b09006e00d80071be900860038084803f001c6b8401b805a026400080d70b6e150c27080790896006c800802720f5006e01680d700f2))) (q (q (ReplayFast.packedGroup 6 0x2b82017c24b22b6428c6c3824f004f02440398037012d009603c80f71bbd007e03c800118aa007c04281dd002e006c06584e7025e03dc50d8e450d5e393200fc00118aa01e4042801b09ce04bc02a81dd002e1c643808e850196353c0978df51ebe34fc357853d15a500766fc8d530212343200dc085002a024a00bc085001e150c00a400180f2423c0598043010a077400c809d0a9e42040238001011632940a68921003a01aa000c01f03ba023400080171d6602ac2ec80328023016c02a8d70801b003402a847108ea105c010801101f202ec05084b9098a00fc832802509ce033402c807d0df21bf4381873b0035009623a800d01ee140404985030bf6009c1c0804d010e3f9200dc06f00aa02a481b8c3918ee14440aa81a8802311d40108471082e003402a80350022121425590650a4a030c060808d0152086c3b38187244d004601a847500a60154006801109a60094007802f1e9623ac24e85b10035009618084a90c8e12040124035801a028423a805301ee11c402a8021098612dc008890f06020bf4832802509ce061c2888062804b140404d8503014a1aac0a48070804300842fc800e802311d4029809f001a015407b80a100de004405c804d009e0184034827f02aa02dc05484d31e1214240938063004a00d461c8a7719d500d6103919e804b35d469e810918f50046050804108ea014c04f80f7002e009403680b506120174025801109a60e54730867c802312a424080110a0646a401a40618172453402740558162154c7ed806f000a077c02a814d12423294847801f015a018400b85d9008601946ea804d01ae028a02ac005031e015203ac04106460cac292400581ee0012032c2ed063e0222030c0410652239a02acc5500de016c02a855503be37f202ad15f004216dc6fa86af1516108c05e8de71a1235e42ba404180820192002c005009202647ed40058092154c002802d0152008402a807f00de291452786d10d861b240f68a4d062e292a01dc0bf1fb500b603c800d801a01847ea804f017202ac7598f6d00ee02ba006c02d001a01bc0168dfb01ee02a41ed80750076375402f81510156005c00e804d04fe153c8849081224618547858417018e282451982bd033e020a063c0c72432359a063c5a50ad2465a016cfdb005a02fe02a8098815f0c2c0504075815201d47598fd500de375402f8a2a815302a41258ed9015e01bc05f81511af902fe054824b00de02bc76c8d8902a21fb2054cc551bf6095c03740a1818e11c202ac0a1013e0152043c38300fd01de18080f101da02fc04381e901a1014e05485ff00a501a6034809f0611019603b806480bf01dc02f4087810e2f32063c42f179902c60ad8bcc80c301845e640a3818e2ac204ec0d31019006600c80ca8087010c06a408b816201e2013c5cf004d021e030808680531da4014401981460062035c47f0139019e04580f700cd0146035805103210126001808e801b3b6413680ad2212153c00681e70132029406786ab0cc21492006cd4f04da153c8849213024e3b6402480cf014e0032019c36d094e0b24019400d81920032024d109015a0262009c0130355009e2b1912a801b012454186c31501000600680270001010e0218000803300640004049801a0122029d2310001003e0078000805b00340164009801a0022011c0530045028e02980a2813b014c04e40d7801a03a206ac053042d0206040800081a3014c006820e8197014c06540cf838a0002066c3610001032600683be818b07cc00040c3801a1eb2060c2f9000102fe02980f2817b458c00040bb81de000205ccdad000102de7a18000816b0a6400040038002003400140b39e7e0002054cfd90001029e00690e0814b014c33140a19fc6000204fc0c30001026e39680008133003431a406d80da000204bc00d1c31025600682108127014c2254091801a33f2046c00d07ad022e0068e0680ff003413d4075801a09da039c00d1b9901be0068dc880cf003405d4065801a091a030c0650001017e006824280bb2624000404f81820002026cec10001012e0c08000808f00046d791510b410106000806f072100860298001085600844c4403380661b5436486e316b500ce01986d10dba2dd2019cb570d862d62015c00d04f1006e3508152801b00ac03c910f003600cc582800c8067000401581e5011a05da006c079005646ac00d809f0066011c033800d18420004025800d80020134015801b008e019c03c876b03ca46ac2aa808d021a2f3401c8033014e1c047268d2708b6169c46880411d0a00347b8404d8002115c015404b824e00ac03c81e50aaa02341e54047805601e48878dfa808305543fc403788b61abc29e91bc805701e407b801b039a448c20b8037039a37ec000810d179a006c89184170a9e084c01580390066046472680731c8a349c018c12b009d00ae8fd80010056006c03c92550a923bac018804100c239b40008053021a2f3400d841b09c24684011879513550106000807924aa3bac0188d670002006c0868bcd00ba00e40198d2702560284382912310c2105c20240319c7a396400d80b7023100ae8a78078803701e43b18041003631dc03c9255003601fc63d401ba00201e400d804100fe37dc02980790036442402f80470a8a41ec2708f3d0956008a00dc05300021e0401986311d52) (ReplayFast.packedGroup 4 0x153c00080a9005a005c046807f0079005e2a78005043a44d41059052802b03dc0028de301ee00047258007001e0004054821d0b4e23cc34d801501ee00046a4803b1b9d005610e800f000e000405485a711e61a6c34b80390a9e03dc0068ddd1b9e00c489a8d00800f03dc000802d189a001c007c0050002003a003c001002600b461c854f001a001404c8c77000e31f2006c00d000a0004037800f8c4a187c736400d8002001404c800d22360122006c001000a02642a184e1043a0fa403380290046006425b81f4800b01e4000802d2212153c00080a9000a008400a800f001a03dc10d8016801f153c00784e1018a419424e85b10d42011200bcd6718da349c6728e44801b087403780010152153c010800d00ea00ac6ea8a2a802b000403f8005011a02a42a7806f08ea00845228a4f0da207b2002c001000a01e2004c001015208746ea805f00560022005c00b000200b2009c0550005000604280010a9e0252000c02500f201546a78079004a01540008c550036007c093808503ba005c27384e309ca005438c87010ede009c00983df02a5004e00f808500f2009402a861503ba000462a80170036139c05084f7024e1c6438488e10e021dbc27284e3005e00cc053805f01963754009403380be456c2b58d87004e375486a807b0342)) (q (ReplayFast.packedGroup 3 0x40dc38488e10f36005c00883c121aa0064357853d021e1ba458d808d06e20cf43f88b3c8033001c0078015002e00441e08001002602a481b870911921e6c00c86970e0e1cec470854f001a08746fb8b151c5e44d467080fb13fa02046f24011802a00440038001002a004c05490370e1223243cd801700321a5c38083dd0a9e35442d38b15239e351c89a8cea8033000480a8d51001a00040eb8df6802f00040028e6d0002005400980051aee006434b800d000a39ac1e08007000202a400a90370e0e1cec009853d002d006600380010152005481b87091192004c007800d000a170c2d284010039005e00680050196) (ReplayFast.packedGroup 1 0x37821d000e002c0008003005a0014004808f00ae123c1ff856b00a1001e007800d000a032c2a780010152087400380150026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28646 : (runProg 6 (evenMask 217) (s28646,get4 s28646 0) p28646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h102 h103 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have u64 := (R (R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116) u128 128)
  have good : Claims4 f s28646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z4741 u8 8) u72 72),Z934,Z934⟩,⟨Z1765,Z6875,Z1765,Z1765⟩,⟨Z2841,(R (R Z7639 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R Z166 u8 8),Z4120,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1154,(R (R Z4857 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u121 Z2102 121),Z7054,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z596,Z4388,Z596,Z596⟩,⟨(R u91 Z1381 91),Z5441,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R (R Z7322 u21 21) u85 85),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3372⟩,⟨⟨Z770,Z4564,Z770,Z770⟩,⟨Z1545,Z6729,Z1545,Z1545⟩,⟨Z2586,(R (R Z7492 u21 21) u85 85),Z2586,Z2586⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4004 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z4776 u8 8) u72 72),Z990,Z990⟩,⟨(R u108 Z1846 108),Z6922,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2869,Z7685,Z2869,Z2869⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4174,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4899 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2201 108),Z7085,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u110 Z3194 110)⟩,⟨⟨Z668,Z4446,Z668,Z668⟩,⟨(R u91 Z1424 91),Z5505,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z7351,Z2406,Z2406⟩,Z3432⟩,⟨⟨Z796,Z4600,Z796,Z796⟩,⟨(R u91 Z1580 91),Z6771,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7519,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3689⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4040 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1037 u116 116),(R (R Z4802 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1898 101),Z6948,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7744 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4252,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),Z5116,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2262 108),Z7115,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u64 Z3266 64)⟩,⟨⟨Z700,Z4494,Z700,Z700⟩,⟨Z1502,Z5649,Z1502,Z1502⟩,⟨(R (R Z2457 u44 44) u46 46),Z7395,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,Z3477⟩,⟨⟨Z826,Z4652,Z826,Z826⟩,⟨(R u64 Z1626 64),(R (R Z6806 u21 21) u85 85),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2776 u38 38),(R (R Z7568 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4082,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,(R (R Z4834 u8 8) u72 72),Z1132,Z1132⟩,⟨Z2011,Z6977,Z2011,Z2011⟩,⟨(R u121 Z2973 121),Z7810,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z483 10),Z4318,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1253 u72 72),Z5320,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z7294 u21 21) u85 85),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,(R u64 Z3282 64)⟩,⟨⟨Z739,Z4532,Z739,Z739⟩,⟨Z1518,Z5813,Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z7442,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3563⟩,⟨⟨Z905,Z4694,Z905,Z905⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6830,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2803 u102 102),(R (R Z7594 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3980 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R (R Z4752 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z6881,Z1788,Z1788⟩,⟨Z2850,Z7649,Z2850,Z2850⟩⟩,⟨⟨(R Z189 u72 72),Z4132,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1168,(R (R Z4864 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u10 Z2137 10),(R (R Z7064 u52 52) u116 116),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z609 108),Z4404,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5453,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,Z3378⟩,⟨⟨Z774,Z4574,Z774,Z774⟩,⟨Z1550,(R (R Z6735 u21 21) u85 85),Z1550,Z1550⟩,⟨(R Z2590 u116 116),(R (R Z7498 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R (R Z4783 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u108 Z1855 108),(R (R Z6928 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u64 Z2879 64),(R (R Z7701 u52 52) u116 116),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4202,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1201,(R (R Z4903 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2222 u123 123),(R (R Z7095 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u10 Z672 10),Z4456,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1428 91),Z5535,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,Z7359,Z2424,Z2424⟩,Z3445⟩,⟨⟨(R Z802 u8 8),Z4608,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),Z6782,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2708 37),Z7526,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3694⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4048 u8 8) u72 72),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1041 u116 116),(R (R Z4809 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1903 101),(R (R Z6959 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2939 121),Z7761,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4278,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1232,Z5136,Z1232,Z1232⟩,⟨(R u108 Z2266 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u110 Z707 110),Z4506,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1506,Z5734,Z1506,Z1506⟩,⟨(R u108 Z2466 108),(R (R Z7413 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3491⟩,⟨⟨Z830,Z4662,Z830,Z830⟩,⟨Z1643,(R (R Z6810 u21 21) u85 85),Z1643,Z1643⟩,⟨Z2780,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z2780,Z2780⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R (R Z4839 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z2035 u8 8) u38 38),Z6990,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7843 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4336,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1344,Z5350,Z1344,Z1344⟩,⟨(R u101 Z2313 101),Z7302,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u64 Z3289 64)⟩,⟨⟨Z752,Z4540,Z752,Z752⟩,⟨Z1527,Z5851,Z1527,Z1527⟩,⟨Z2537,(R (R Z7457 u52 52) u116 116),Z2537,Z2537⟩,Z3574⟩,⟨⟨Z910,Z4710,Z910,Z910⟩,⟨Z1712,Z6839,Z1712,Z1712⟩,⟨Z2807,(R (R Z7602 u21 21) u85 85),Z2807,Z2807⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),(R (R Z4759 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u103 103),(R (R Z6888 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2857 u103 103),Z7658,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z193 u72 72),Z4140,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1181,(R (R Z4876 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z7069 u21 21) u85 85),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u121 Z3149 121)⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u27 Z1398 27),Z5462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7333,Z2388,Z2388⟩,Z3385⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨(R u27 Z1558 27),(R (R Z6744 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7504,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4022 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),(R (R Z4789 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1867 u116 116),Z6936,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2901,Z7725,Z2901,Z2901⟩⟩,⟨⟨(R Z298 u102 102),Z4218,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,Z5077,Z1206,Z1206⟩,⟨(R u108 Z2254 108),(R (R Z7099 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3251⟩,⟨⟨(R u10 Z677 10),Z4466,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5587,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2432 u103 103),Z7372,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3452⟩,⟨⟨Z809,Z4618,Z809,Z809⟩,⟨(R u91 Z1597 91),Z6791,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),Z7537,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z4815 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1961 37),(R (R Z6963 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2946,(R (R Z7772 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4290,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1240,Z5174,Z1240,Z1240⟩,⟨(R u108 Z2271 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u110 Z717 110),Z4516,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1510,Z5747,Z1510,Z1510⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z7420 u21 21) u85 85),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3510⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4672,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1653,(R (R Z6816 u21 21) u85 85),Z1653,Z1653⟩,⟨Z2786,(R (R Z7579 u21 21) u85 85),Z2786,Z2786⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R (R Z4847 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7005 u52 52) u116 116),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z550 91),Z4358,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5371,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u110 Z2358 110),Z7308,(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3331⟩,⟨⟨Z757,Z4548,Z757,Z757⟩,⟨Z1537,Z5870,Z1537,Z1537⟩,⟨Z2558,(R (R Z7479 u52 52) u116 116),Z2558,Z2558⟩,Z3579⟩,⟨⟨Z924,Z4720,Z924,Z924⟩,⟨(R Z1735 u38 38),Z6845,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2829,(R (R Z7609 u21 21) u85 85),Z2829,Z2829⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),(R (R Z4766 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,(R (R Z6897 u52 52) u116 116),Z1819,Z1819⟩,⟨Z2862,(R (R Z7678 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4154,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,(R (R Z4887 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z2194 u44 44) u59 59),Z7080,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3167⟩,⟨⟨Z643,Z4436,Z643,Z643⟩,⟨(R u27 Z1404 27),Z5492,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R (R Z7339 u52 52) u116 116),Z2398,Z2398⟩,Z3412⟩,⟨⟨Z784,Z4592,Z784,Z784⟩,⟨(R u27 Z1565 27),Z6765,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,Z7512,Z2639,Z2639⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4032 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R Z4798 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1881 37),(R (R Z6942 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2909 u128 128),Z7733,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z4232,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1214,Z5099,Z1214,Z1214⟩,⟨(R u108 Z2258 108),(R (R Z7105 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z685,Z4476,Z685,Z685⟩,⟨(R (R Z1498 u85 85) u89 89),Z5606,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u64 Z2443 64),Z7389,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3470⟩,⟨⟨Z819,Z4634,Z819,Z819⟩,⟨(R u64 Z1615 64),Z6798,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2754,Z7558,Z2754,Z2754⟩,Z3752⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨Z1112,(R (R Z4826 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1971 37),(R (R Z6969 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2952 57),(R (R Z7791 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4306,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1249,Z5259,Z1249,Z1249⟩,⟨(R u108 Z2275 108),Z7165,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u64 Z3278 64)⟩,⟨⟨Z728,Z4524,Z728,Z728⟩,⟨Z1514,Z5751,Z1514,Z1514⟩,⟨(R u57 Z2490 57),Z7432,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3546⟩,⟨⟨Z896,Z4682,Z896,Z896⟩,⟨(R Z1657 u128 128),(R (R Z6825 u52 52) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2794,(R (R Z7588 u21 21) u85 85),Z2794,Z2794⟩,Z3814⟩⟩,⟨⟨⟨Z161,Z4112,Z161,Z161⟩,⟨(R Z1144 u85 85),(R (R Z4852 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2067 57),Z7029,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z565,Z4372,Z565,Z565⟩,⟨(R u27 Z1374 27),Z5415,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2367 110),Z7315,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3352⟩,⟨⟨Z761,Z4556,Z761,Z761⟩,⟨Z1541,Z6716,Z1541,Z1541⟩,⟨Z2574,Z7486,Z2574,Z2574⟩,Z3599⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨(R Z1759 u102 102),(R (R Z6859 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2834,(R (R Z7625 u21 21) u85 85),Z2834,Z2834⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R (R Z4745 u8 8) u72 72),Z935,Z935⟩,⟨Z1773,Z6876,Z1773,Z1773⟩,⟨Z2843,Z7644,Z2843,Z2843⟩⟩,⟨⟨(R Z167 u8 8),Z4122,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1156,(R (R Z4858 u8 8) u72 72),Z1156,Z1156⟩,⟨Z2112,(R (R Z7055 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z598 108),Z4390,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),Z5442,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),(R (R Z7323 u21 21) u85 85),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3373⟩,⟨⟨Z771,Z4568,Z771,Z771⟩,⟨Z1546,Z6732,Z1546,Z1546⟩,⟨Z2587,(R (R Z7493 u21 21) u85 85),Z2587,Z2587⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R (R Z4777 u8 8) u72 72),Z992,Z992⟩,⟨(R u108 Z1849 108),Z6923,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u64 Z2873 64),Z7688,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4178,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z4900 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2203 108),Z7090,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z669,Z4448,Z669,Z669⟩,⟨(R u91 Z1425 91),Z5506,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,Z7354,Z2407,Z2407⟩,Z3434⟩,⟨⟨(R Z798 u8 8),Z4602,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),Z6774,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u123 123),Z7520,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4042 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u116 116),(R (R Z4803 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1899 101),Z6949,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7746,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4262,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1228,Z5125,Z1228,Z1228⟩,⟨(R u108 Z2263 108),Z7116,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u110 Z701 110),Z4498,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1503,Z5659,Z1503,Z1503⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z7398 u21 21) u85 85),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3483⟩,⟨⟨(R Z827 u72 72),Z4654,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1627,(R (R Z6807 u21 21) u85 85),Z1627,Z1627⟩,⟨(R Z2777 u38 38),(R (R Z7569 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,(R (R Z4836 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2028,(R (R Z6978 u52 52) u116 116),Z2028,Z2028⟩,⟨(R u121 Z2974 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4320,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z5323,Z1307,Z1307⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7296,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u64 Z3283 64)⟩,⟨⟨Z742,Z4534,Z742,Z742⟩,⟨Z1521,Z5839,Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z7445,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3564⟩,⟨⟨Z906,Z4702,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6835 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2804 u102 102),(R (R Z7595 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3982 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z951 27),(R (R Z4755 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1799,Z6885,Z1799,Z1799⟩,⟨(R Z2853 u103 103),Z7650,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z190 u72 72),Z4134,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1170 u21 21),(R (R Z4867 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7065,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z610 108),Z4408,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,Z5457,Z1394,Z1394⟩,⟨Z2382,(R (R Z7329 u21 21) u85 85),Z2382,Z2382⟩,Z3380⟩,⟨⟨Z775,Z4576,Z775,Z775⟩,⟨Z1552,Z6736,Z1552,Z1552⟩,⟨(R Z2591 u116 116),(R (R Z7499 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4784 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1857,Z6930,Z1857,Z1857⟩,⟨Z2888,Z7703,Z2888,Z2888⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4210,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1202,Z5041,Z1202,Z1202⟩,⟨(R u108 Z2251 108),(R (R Z7096 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z673,Z4458,Z673,Z673⟩,⟨(R u91 Z1429 91),Z5538,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7362,Z2427,Z2427⟩,Z3446⟩,⟨⟨(R Z803 u8 8),Z4610,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),Z6783,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),(R (R Z7527 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4810 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6960 u21 21) u85 85),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z7763 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4280,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1234,Z5141,Z1234,Z1234⟩,⟨(R u108 Z2267 108),Z7134,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u64 Z3271 64)⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨Z1507,Z5735,Z1507,Z1507⟩,⟨(R u108 Z2468 108),(R (R Z7415 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3495⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4666,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1644,(R (R Z6813 u21 21) u85 85),Z1644,Z1644⟩,⟨Z2781,(R (R Z7575 u21 21) u85 85),Z2781,Z2781⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R (R Z4842 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2037 u8 8) u38 38),Z6996,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4342,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1348,Z5352,Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R (R Z7303 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3317⟩,⟨⟨Z753,Z4542,Z753,Z753⟩,⟨Z1533,Z5852,Z1533,Z1533⟩,⟨Z2541,Z7463,Z2541,Z2541⟩,Z3575⟩,⟨⟨Z914,Z4714,Z914,Z914⟩,⟨Z1726,Z6840,Z1726,Z1726⟩,⟨Z2808,(R (R Z7603 u21 21) u85 85),Z2808,Z2808⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3990 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),(R (R Z4761 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,Z6889,Z1815,Z1815⟩,⟨(R Z2858 u103 103),Z7662,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4142,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,(R (R Z4882 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u110 Z2160 110),Z7071,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u121 Z3150 121)⟩,⟨⟨Z621,Z4430,Z621,Z621⟩,⟨(R u27 Z1399 27),Z5463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z7334,Z2389,Z2389⟩,Z3386⟩,⟨⟨Z780,Z4586,Z780,Z780⟩,⟨(R u27 Z1559 27),Z6745,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7507,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4024 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,(R (R Z4792 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1878 37),Z6937,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7727 u52 52) u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1208,Z5089,Z1208,Z1208⟩,⟨(R u108 Z2255 108),(R (R Z7102 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3257⟩,⟨⟨Z679,Z4468,Z679,Z679⟩,⟨(R Z1470 u25 25),Z5594,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2433 u103 103),(R (R Z7373 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3463⟩,⟨⟨Z813,Z4620,Z813,Z813⟩,⟨(R u91 Z1598 91),(R (R Z6793 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),(R (R Z7542 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z4818 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1962 37),(R (R Z6966 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),Z7774,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z463 10),Z4292,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1242,Z5177,Z1242,Z1242⟩,⟨(R u108 Z2272 108),Z7143,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z718 u74 74),Z4518,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,Z5748,Z1511,Z1511⟩,⟨(R u110 Z2476 110),(R (R Z7421 u21 21) u85 85),(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3512⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R Z1654 u128 128),Z6819,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2788,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z2788,Z2788⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R (R Z4848 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7006,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z4362,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5372,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u110 Z2359 110),Z7309,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3333⟩,⟨⟨Z758,Z4550,Z758,Z758⟩,⟨Z1538,Z5871,Z1538,Z1538⟩,⟨Z2560,Z7480,Z2560,Z2560⟩,Z3589⟩,⟨⟨Z926,Z4724,Z926,Z926⟩,⟨(R Z1737 u38 38),Z6848,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2830,(R (R Z7610 u21 21) u85 85),Z2830,Z2830⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4767 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z6899,Z1822,Z1822⟩,⟨Z2863,Z7680,Z2863,Z2863⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4156,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R (R Z4888 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7082 u21 21) u85 85),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u64 Z3173 64)⟩,⟨⟨Z645,Z4438,Z645,Z645⟩,⟨(R u91 Z1421 91),Z5493,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z7341,Z2401,Z2401⟩,Z3413⟩,⟨⟨Z787,Z4594,Z787,Z787⟩,⟨(R u27 Z1570 27),(R (R Z6766 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7513,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3663⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4034 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1029,(R (R Z4799 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1882 37),Z6944,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2910 u116 116) u128 128),Z7736,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R Z324 u8 8),Z4240,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1219,Z5101,Z1219,Z1219⟩,⟨(R u108 Z2259 108),Z7110,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u10 Z688 10),Z4478,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5634,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2444,Z7390,Z2444,Z2444⟩,Z3472⟩,⟨⟨Z822,Z4642,Z822,Z822⟩,⟨Z1620,Z6801,Z1620,Z1620⟩,⟨Z2766,Z7559,Z2766,Z2766⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4072,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,(R (R Z4827 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1972 37),Z6971,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2953 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4308,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1250 u72 72),Z5261,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,(R (R Z7167 u52 52) u116 116),Z2276,Z2276⟩,(R u64 Z3279 64)⟩,⟨⟨Z729,Z4526,Z729,Z729⟩,⟨Z1515,Z5752,Z1515,Z1515⟩,⟨(R u57 Z2497 57),Z7439,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3547⟩,⟨⟨Z898,Z4688,Z898,Z898⟩,⟨(R Z1658 u128 128),Z6826,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2797,(R (R Z7589 u21 21) u85 85),Z2797,Z2797⟩,Z3816⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4114,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z4854 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z7031 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u10 Z576 10),Z4382,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5417,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u110 Z2368 110),Z7317,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3353⟩,⟨⟨Z764,Z4558,Z764,Z764⟩,⟨Z1542,(R (R Z6718 u21 21) u85 85),Z1542,Z1542⟩,⟨Z2577,(R (R Z7489 u21 21) u85 85),Z2577,Z2577⟩,Z3602⟩,⟨⟨Z931,Z4732,Z931,Z931⟩,⟨(R Z1760 u102 102),Z6860,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2836,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z2836,Z2836⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z938 27),(R (R Z4749 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1782,(R (R Z6878 u52 52) u116 116),Z1782,Z1782⟩,⟨Z2845,Z7647,Z2845,Z2845⟩⟩,⟨⟨Z183,Z4126,Z183,Z183⟩,⟨Z1158,(R (R Z4861 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2117,Z7056,Z2117,Z2117⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z600 108),Z4400,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),Z5443,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R (R Z7324 u21 21) u85 85),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3375⟩,⟨⟨Z772,Z4570,Z772,Z772⟩,⟨Z1547,Z6733,Z1547,Z1547⟩,⟨(R Z2588 u116 116),(R (R Z7496 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z4778 u8 8) u72 72),Z995,Z995⟩,⟨Z1851,Z6924,Z1851,Z1851⟩,⟨(R u64 Z2874 64),(R (R Z7693 u52 52) u116 116),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4180,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,(R (R Z4901 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2205 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3202⟩,⟨⟨Z670,Z4450,Z670,Z670⟩,⟨(R u91 Z1426 91),Z5507,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z7357,Z2414,Z2414⟩,Z3441⟩,⟨⟨(R Z799 u8 8),Z4604,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z6775 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,Z7522,Z2700,Z2700⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4044 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u116 116),(R (R Z4806 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1901 101),Z6950,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R (R Z7759 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4270,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1229,Z5126,Z1229,Z1229⟩,⟨(R u108 Z2264 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u64 Z3268 64)⟩,⟨⟨Z705,Z4500,Z705,Z705⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R u110 Z2463 110),Z7400,(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3486⟩,⟨⟨(R Z828 u72 72),Z4658,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,(R (R Z6808 u21 21) u85 85),Z1635,Z1635⟩,⟨(R Z2778 u38 38),(R (R Z7570 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4086,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R (R Z4837 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z2033 u8 8) u38 38),Z6982,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4326,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u10 Z1324 10),Z5333,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7297,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u64 Z3284 64)⟩,⟨⟨Z747,Z4536,Z747,Z747⟩,⟨Z1524,Z5847,Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z7448,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3568⟩,⟨⟨Z908,Z4706,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6836,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2805 u102 102),(R (R Z7600 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3984 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),(R (R Z4757 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1812 u103 103),Z6886,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2855 u103 103),Z7655,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z191,Z4136,Z191,Z191⟩,⟨(R Z1174 u21 21),(R (R Z4872 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u110 Z2148 110),Z7066,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z611 108),Z4420,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),Z5460,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2383,(R (R Z7330 u21 21) u85 85),Z2383,Z2383⟩,Z3382⟩,⟨⟨Z776,Z4580,Z776,Z776⟩,⟨Z1553,Z6738,Z1553,Z1553⟩,⟨(R Z2593 u116 116),Z7502,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R (R Z4785 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u108 Z1859 108),(R (R Z6933 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2889,(R (R Z7708 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4214,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1203,Z5053,Z1203,Z1203⟩,⟨(R u108 Z2252 108),(R (R Z7097 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3211⟩,⟨⟨Z674,Z4462,Z674,Z674⟩,⟨(R u91 Z1430 91),Z5582,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),(R (R Z7366 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3447⟩,⟨⟨Z806,Z4614,Z806,Z806⟩,⟨(R u91 Z1592 91),Z6785,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R (R Z7535 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R (R Z4811 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 Z1959 37),(R (R Z6961 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2942 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4286,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,Z5144,Z1236,Z1236⟩,⟨(R u108 Z2268 108),Z7137,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u110 Z712 110),Z4512,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1508,Z5736,Z1508,Z1508⟩,⟨Z2470,(R (R Z7418 u21 21) u85 85),Z2470,Z2470⟩,Z3508⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1646,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),Z1646,Z1646⟩,⟨Z2783,(R (R Z7576 u21 21) u85 85),Z2783,Z2783⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R (R Z4845 u8 8) u72 72),Z1138,Z1138⟩,⟨Z2054,(R (R Z6997 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u121 Z2979 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4346,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5366,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2317 101),Z7305,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3319⟩,⟨⟨Z754,Z4544,Z754,Z754⟩,⟨Z1534,Z5859,Z1534,Z1534⟩,⟨Z2547,(R (R Z7464 u52 52) u116 116),Z2547,Z2547⟩,Z3577⟩,⟨⟨Z921,Z4716,Z921,Z921⟩,⟨(R Z1733 u38 38),Z6843,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2813,(R (R Z7607 u21 21) u85 85),Z2813,Z2813⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3992 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),(R (R Z4764 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),Z6890,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2859,(R (R Z7663 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4146,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1183,(R (R Z4885 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2170,Z7072,Z2170,Z2170⟩,Z3155⟩,⟨⟨Z640,Z4432,Z640,Z640⟩,⟨(R u27 Z1402 27),Z5488,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7335,Z2392,Z2392⟩,Z3388⟩,⟨⟨Z781,Z4588,Z781,Z781⟩,⟨(R u27 Z1560 27),Z6746,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z7509,Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4026 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1021,(R (R Z4793 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1879 37),Z6938,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7728 u52 52) u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),Z4226,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨(R u108 Z2256 108),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u10 Z682 10),Z4470,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5596,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),Z7375,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3465⟩,⟨⟨Z815,Z4622,Z815,Z815⟩,⟨Z1603,Z6795,Z1603,Z1603⟩,⟨(R Z2748 u85 85),Z7544,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,(R (R Z4819 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1969 37),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),(R (R Z7787 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4298,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1245,Z5189,Z1245,Z1245⟩,⟨(R u108 Z2273 108),(R (R Z7148 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u64 Z3276 64)⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨Z1512,Z5749,Z1512,Z1512⟩,⟨(R u108 Z2479 108),Z7426,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3539⟩,⟨⟨Z887,Z4678,Z887,Z887⟩,⟨(R Z1655 u128 128),Z6821,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2790,(R (R Z7585 u21 21) u85 85),Z2790,Z2790⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u85 85),(R (R Z4849 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z7012 u52 52) u116 116),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2998⟩,⟨⟨(R u91 Z557 91),Z4366,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5401,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u110 Z2362 110),Z7310,(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3341⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨Z1539,Z5872,Z1539,Z1539⟩,⟨(R Z2563 u52 52),(R (R Z7483 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3593⟩,⟨⟨Z927,Z4726,Z927,Z927⟩,⟨Z1752,(R (R Z6852 u52 52) u116 116),Z1752,Z1752⟩,⟨Z2831,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z2831,Z2831⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4000 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z4770 u8 8) u72 72),Z985,Z985⟩,⟨Z1825,Z6917,Z1825,Z1825⟩,⟨(R u64 Z2867 64),(R (R Z7682 u52 52) u116 116),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4162,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R (R Z4890 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),Z7083,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u110 Z3192 110)⟩,⟨⟨Z647,Z4442,Z647,Z647⟩,⟨(R u91 Z1422 91),Z5503,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R (R Z7349 u52 52) u116 116),Z2403,Z2403⟩,Z3415⟩,⟨⟨Z789,Z4596,Z789,Z789⟩,⟨(R u27 Z1571 27),Z6767,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7514,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4036 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4800 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1885 37),(R (R Z6946 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z7737 u52 52) u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z326,Z4242,Z326,Z326⟩,⟨(R Z1224 u8 8),Z5111,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2260 108),Z7113,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z695 u46 46),Z4482,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1500,Z5637,Z1500,Z1500⟩,⟨(R u64 Z2445 64),(R (R Z7392 u52 52) u116 116),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3473⟩,⟨⟨(R Z824 u72 72),Z4646,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u64 Z1621 64),(R (R Z6802 u52 52) u116 116),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2771,(R (R Z7561 u52 52) u116 116),Z2771,Z2771⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z4831 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1973 37),Z6972,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2954 57),Z7794,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z480 10),Z4310,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1251 u72 72),Z5262,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z7168 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u64 Z3280 64)⟩,⟨⟨Z732,Z4528,Z732,Z732⟩,⟨Z1516,Z5783,Z1516,Z1516⟩,⟨(R u57 Z2499 57),(R (R Z7440 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3548⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6827,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2800 u102 102),(R (R Z7592 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3817⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4116,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1146 u85 85),(R (R Z4855 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R u10 Z579 10),Z4384,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1379 91),Z5431,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2371 110),(R (R Z7320 u21 21) u85 85),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3355⟩,⟨⟨Z765,Z4560,Z765,Z765⟩,⟨Z1543,Z6726,Z1543,Z1543⟩,⟨Z2584,(R (R Z7490 u21 21) u85 85),Z2584,Z2584⟩,Z3603⟩,⟨⟨Z932,(R (R Z4733 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1761 u102 102),Z6861,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2837,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z2837,Z2837⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3978 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),(R (R Z4751 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R (R Z6879 u52 52) u116 116),Z1787,Z1787⟩,⟨Z2847,(R (R Z7648 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R Z188 u72 72),Z4130,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1167,(R (R Z4862 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u10 Z2126 10),Z7058,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z3137 121)⟩,⟨⟨Z608,Z4402,Z608,Z608⟩,⟨(R u91 Z1390 91),Z5452,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R (R Z7327 u21 21) u85 85),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3376⟩,⟨⟨Z773,Z4572,Z773,Z773⟩,⟨Z1548,Z6734,Z1548,Z1548⟩,⟨(R Z2589 u116 116),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R (R Z4780 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u108 Z1853 108),Z6927,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2875,Z7695,Z2875,Z2875⟩⟩,⟨⟨(R Z272 u38 38),Z4186,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z7092,Z2214,Z2214⟩,(R u110 Z3203 110)⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u91 Z1427 91),Z5508,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z7358 u52 52) u116 116),Z2418,Z2418⟩,Z3443⟩,⟨⟨(R Z801 u8 8),Z4606,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),Z6779,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2703 37),Z7523,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3692⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4046 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1040 u116 116),(R (R Z4807 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1902 101),(R (R Z6955 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),Z7760,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4276,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1231,Z5127,Z1231,Z1231⟩,⟨(R u108 Z2265 108),Z7132,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u110 Z706 110),Z4502,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1505,Z5713,Z1505,Z1505⟩,⟨(R u110 Z2465 110),(R (R Z7412 u21 21) u85 85),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3489⟩,⟨⟨(R Z829 u72 72),Z4660,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1640,(R (R Z6809 u21 21) u85 85),Z1640,Z1640⟩,⟨(R Z2779 u38 38),(R (R Z7573 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R (R Z4838 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6988 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2976 121),Z7815,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4328,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1329 u25 25),Z5341,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7298,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u64 Z3288 64)⟩,⟨⟨Z751,Z4538,Z751,Z751⟩,⟨Z1526,Z5849,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3572⟩,⟨⟨Z909,Z4708,Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6837,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z2806,Z2806⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),(R (R Z4758 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u103 103),Z6887,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2856 u103 103),(R (R Z7656 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z192 u72 72),Z4138,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1180,(R (R Z4874 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7068,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z612 u74 74),Z4422,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1396 27),Z5461,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2385,Z7332,Z2385,Z2385⟩,Z3384⟩,⟨⟨Z777,Z4582,Z777,Z777⟩,⟨(R u27 Z1554 27),Z6743,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z7503,Z2594,Z2594⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),(R (R Z4788 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1862 108),Z6935,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2895,(R (R Z7723 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4216,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1205,Z5067,Z1205,Z1205⟩,⟨(R u108 Z2253 108),(R (R Z7098 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u10 Z676 10),Z4464,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1450,Z5583,Z1450,Z1450⟩,⟨(R Z2430 u103 103),Z7368,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3449⟩,⟨⟨Z807,Z4616,Z807,Z807⟩,⟨(R u91 Z1596 91),(R (R Z6789 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z7536,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z4812 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1960 37),(R (R Z6962 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7771,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z4288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,Z5146,Z1238,Z1238⟩,⟨(R u108 Z2269 108),Z7140,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u110 Z713 110),Z4514,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1509,Z5737,Z1509,Z1509⟩,⟨(R u110 (R u108 Z2472 108) 110),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3509⟩,⟨⟨(R u65 Z866 65),Z4670,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,(R (R Z6815 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2784,(R (R Z7578 u21 21) u85 85),Z2784,Z2784⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R (R Z4846 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R Z2058 u102 102) u103 103),Z7001,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z546 91),Z4354,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1355 u89 89),Z5370,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3322⟩,⟨⟨Z755,Z4546,Z755,Z755⟩,⟨Z1535,Z5869,Z1535,Z1535⟩,⟨Z2551,Z7466,Z2551,Z2551⟩,Z3578⟩,⟨⟨Z922,Z4718,Z922,Z922⟩,⟨(R Z1734 u38 38),(R (R Z6844 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2827,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),Z2827,Z2827⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3994 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z4765 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,Z6896,Z1818,Z1818⟩,⟨(R u64 Z2861 64),Z7665,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4148,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,(R (R Z4886 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7078 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3158⟩,⟨⟨Z642,Z4434,Z642,Z642⟩,⟨(R u27 Z1403 27),Z5490,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,Z7338,Z2394,Z2394⟩,Z3390⟩,⟨⟨Z783,Z4590,Z783,Z783⟩,⟨(R u27 Z1564 27),Z6764,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2636,Z7510,Z2636,Z2636⟩,Z3645⟩⟩,⟨⟨⟨Z35,(R (R Z4028 u8 8) u72 72),Z35,Z35⟩,⟨Z1026,(R (R Z4795 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1880 37),Z6941,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2908 u116 116),Z7730,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z4230,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1212,Z5091,Z1212,Z1212⟩,⟨(R u108 Z2257 108),(R (R Z7104 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u10 Z683 10),Z4474,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5604,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2435,(R (R Z7388 u52 52) u116 116),Z2435,Z2435⟩,Z3469⟩,⟨⟨Z816,Z4628,Z816,Z816⟩,⟨Z1606,Z6796,Z1606,Z1606⟩,⟨Z2753,(R (R Z7557 u52 52) u116 116),Z2753,Z2753⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R (R Z4822 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1970 37),(R (R Z6968 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),Z7789,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4300,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1248 u72 72),Z5258,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2274 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u64 Z3277 64)⟩,⟨⟨Z726,Z4522,Z726,Z726⟩,⟨Z1513,Z5750,Z1513,Z1513⟩,⟨Z2488,(R (R Z7430 u52 52) u116 116),Z2488,Z2488⟩,Z3545⟩,⟨⟨Z894,Z4680,Z894,Z894⟩,⟨(R Z1656 u128 128),Z6824,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2792,(R (R Z7586 u21 21) u85 85),Z2792,Z2792⟩,Z3813⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨(R Z1143 u85 85),(R (R Z4851 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7027 u52 52) u116 116),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,Z3052⟩,⟨⟨Z560,Z4370,Z560,Z560⟩,⟨(R u27 Z1372 27),Z5402,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 Z2365 110),Z7312,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3351⟩,⟨⟨Z760,Z4554,Z760,Z760⟩,⟨Z1540,Z6713,Z1540,Z1540⟩,⟨Z2573,(R (R Z7484 u52 52) u116 116),Z2573,Z2573⟩,Z3595⟩,⟨⟨Z928,Z4728,Z928,Z928⟩,⟨Z1754,Z6858,Z1754,Z1754⟩,⟨Z2833,(R (R Z7624 u21 21) u85 85),Z2833,Z2833⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z4773 u8 8) u72 72),Z989,Z989⟩,⟨Z1831,Z6920,Z1831,Z1831⟩,⟨(R u64 Z2868 64),(R (R Z7683 u52 52) u116 116),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z247,Z4166,Z247,Z247⟩,⟨(R Z1196 u85 85),(R (R Z4898 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2198 108),Z7084,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3193⟩,⟨⟨Z666,Z4444,Z666,Z666⟩,⟨(R u91 Z1423 91),Z5504,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7350,Z2404,Z2404⟩,Z3418⟩,⟨⟨Z790,Z4598,Z790,Z790⟩,⟨(R u27 Z1572 27),Z6769,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7518 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4038 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,(R (R Z4801 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R u37 Z1888 37) u38 38),Z6947,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2926 57),Z7739,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z343,Z4250,Z343,Z343⟩,⟨(R Z1225 u8 8),Z5115,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2261 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u64 Z3265 64)⟩,⟨⟨Z699,Z4486,Z699,Z699⟩,⟨Z1501,Z5647,Z1501,Z1501⟩,⟨(R u64 Z2455 64),(R (R Z7393 u52 52) u116 116),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3475⟩,⟨⟨(R Z825 u72 72),Z4650,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u64 Z1622 64),Z6804,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2774 u38 38),(R (R Z7567 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R (R Z4832 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z6974,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2956 57),(R (R Z7808 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z481 10),Z4316,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1252 u72 72),Z5297,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2294 37),Z7170,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u64 Z3281 64)⟩,⟨⟨Z733,Z4530,Z733,Z733⟩,⟨Z1517,Z5785,Z1517,Z1517⟩,⟨(R u57 Z2503 57),Z7441,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3550⟩,⟨⟨Z904,Z4692,Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6829,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4118,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,(R (R Z4856 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z7034,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3105⟩,⟨⟨(R Z590 u44 44),Z4386,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),Z5432,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2374 110),(R (R Z7321 u21 21) u85 85),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3359⟩,⟨⟨Z768,Z4562,Z768,Z768⟩,⟨Z1544,(R (R Z6727 u52 52) u116 116),Z1544,Z1544⟩,⟨Z2585,(R (R Z7491 u21 21) u85 85),Z2585,Z2585⟩,Z3604⟩,⟨⟨Z933,(R (R Z4740 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1763 u102 102),(R (R Z6874 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2839,Z7633,Z2839,Z2839⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28646 ok28646)
