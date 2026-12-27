import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124410560) (lf 1704016) (lf 57349)) (node (lf 1315079681447624708) (lf 954870333855924252) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 141300197744817) (lf 109963645616186) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329681) (lf 8191291192222633558024) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110511187370117) (lf 3211569) (lf 7674728336952530599984) (lf 110511187370117)) (node (lf 129754184654988) (lf 107214061436974) (lf 129754184654988) (lf 129754184654988)) (node (lf 14027399305) (lf 1080962877084827676) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441399517228) (lf 7305793435686459179020) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 117108525670533) (lf 3342685) (lf 129755526299716) (lf 117108525670533)) (node (lf 1098981675520925844) (lf 116561319559252) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1080978823360118984) (lf 9298275998224501112872) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056403) (lf 107761669537806) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 11275427880) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899516968988) (lf 105563585773596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136353804877976) (lf 76974940848136) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792886373586534460) (lf 9445615752638705991700) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335435) (lf 3260681) (lf 130857722298476) (lf 1335435)) (node (lf 15503515783) (lf 963857191004717086) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 14227865684) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 7231763265011608305676) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3506491) (lf 8191345257408394657840) (lf 95118293049477)) (node (lf 97318524477583) (lf 1026927929504596020) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695883) (lf 9298113862040845713436) (lf 1695883) (lf 1695883)) (node (lf 9298240007367613317292) (lf 120955675049996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429659287) (lf 3539303) (lf 9445732873716808532038) (lf 14429659287)) (node (lf 4362543157) (lf 1135024766928781398) (lf 4362543157) (lf 4362543157)) (node (lf 14698602707) (lf 9297996777246626889772) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 8781641049076476379150) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 14362894422) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 10603986974) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126021967399051474) (lf 7674512142180183867400) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104127525053) (lf 8707863083279293595668) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 565253) (lf 3391763) (lf 7305793446681575456800) (lf 565253)) (node (lf 828759099802173576) (lf 107213658783784) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172896167502018) (lf 17047617662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741859012) (lf 96766418878476) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 927837190347636870) (lf 3342661) (lf 108864268189756) (lf 927837190347636870)) (node (lf 35737416622121) (lf 131953878720570) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480269) (lf 9372080982320913285148) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 81373390077966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122774184073) (lf 3424627) (lf 122060555403356) (lf 84122774184073)) (node (lf 16711688377) (lf 131956697751652) (lf 16711688377) (lf 16711688377)) (node (lf 14832804037) (lf 1144008871808598060) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 114359142055956) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 711652313336627224) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 16107503656) (lf 8523341883) (lf 8523341883)) (node (lf 139103053717661) (lf 130851011411976) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 130852622024736) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 120957017227296) (lf 10134560903)) (node (lf 4094042157) (lf 107213927219244) (lf 4094042157) (lf 4094042157)) (node (lf 8486466154191170060422) (lf 7084306414808068325404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 8191075021639542636556) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 3342673) (lf 8781541999571487998020) (lf 46731190542357)) (node (lf 132504104607913) (lf 1144019867797536832) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448463) (lf 9297969753449839362088) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347121) (lf 8707583856803861233678) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1286173) (lf 3416479) (lf 140753461313646) (lf 1286173)) (node (lf 35738222026781) (lf 1144050657881211000) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967038103) (lf 9298276011418640646208) (lf 14967038103) (lf 14967038103)) (node (lf 17114816699) (lf 7674638249566820237332) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357631641) (lf 131954482806808) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356260897) (lf 98967723868206) (lf 35738356260897) (lf 35738356260897)) (node (lf 105785658228184424664186958) (lf 7305757404690416893960) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 130854501072956) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 122060555403356) (lf 548871)) (node (lf 1315106070263595012) (lf 1026927927893983260) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 141300197728441) (lf 138550948364346) (lf 141300197728441) (lf 141300197728441)) (node (lf 53332555735073) (lf 120955406614536) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900803497552822404) (lf 3391797) (lf 8707746005082144538672) (lf 900803497552822404)) (node (lf 1433647) (lf 1135002772938129454) (lf 1433647) (lf 1433647)) (node (lf 745539) (lf 837755299040804892) (lf 745539) (lf 745539)) (node (lf 132507057873069) (lf 8707745985290935238668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 8117504250012521594950) (lf 7822230220957885309074)) (node (lf 466967) (lf 131955624009812) (lf 466967) (lf 466967)) (node (lf 131955422773448) (lf 7379481350381815316524) (lf 131955422773448) (lf 131955422773448)) (node (lf 8389599349) (lf 8117459183229922230286) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730837) (lf 11678081070) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 10469769244) (lf 139101174472891) (lf 139101174472891)) (node (lf 1794139) (lf 78074452492296) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 8707754996888236507156) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597603) (lf 3195149) (lf 7305703374689027883040) (lf 1597603)) (node (lf 2751782921) (lf 1144001176099864606) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 14362083414) (lf 680003) (lf 680003)) (node (lf 59930162520133) (lf 78074720927756) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 918828892453707914) (lf 3326269) (lf 122057602613296) (lf 918828892453707914)) (node (lf 131403519221903) (lf 1116991672963498036) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 1026906483659112476) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 122055186694156) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429708439) (lf 3260781) (lf 8781713137456840015942) (lf 14429708439)) (node (lf 4362543145) (lf 125357412614240) (lf 4362543145) (lf 4362543145)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8781650056275731136526) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326807) (lf 15301959780) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 139648580960286) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68725718605853) (lf 8707529810309797806088) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 130851816718356) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 107762877497376) (lf 10000375941)) (node (lf 163834346553388) (lf 1134999474403246120) (lf 163834346553388) (lf 163834346553388)) (node (lf 8412670172895966150788) (lf 7084261376612771282968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3342663) (lf 120958896275516) (lf 1543675923)) (node (lf 1369129474381430828) (lf 900825487919087680) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376005711) (lf 774706003769131038) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017710) (lf 103363622961166) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893321) (lf 3252619) (lf 129757136912476) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 1135032463510175844) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14295802005) (lf 9298276000423524368428) (lf 14295802005) (lf 14295802005)) (node (lf 8523849851) (lf 129752305074196) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749209) (lf 783709907374686232) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 98967589650476) (lf 12953575611) (lf 12953575611)) (node (lf 1135028616763637916) (lf 7674566185375712411656) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153061709118554334) (lf 108863462883376) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 122056528871456) (lf 11208351879)) (node (lf 59927477755949) (lf 131952939196460) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 9297915703657241051164) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 7231916387398939181068) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 114362363281476) (lf 83418980732527781374738436)) (node (lf 1080969475564880044) (lf 109960491696200) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040845519) (lf 9150449844055423057960) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 7674638246268285353998) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 33537319477261) (lf 3383707) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 92369177608216) (lf 68723570860085) (lf 68723570860085)) (node (lf 999917328870719638) (lf 1144050653250650208) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8707655917696434176020) (lf 2072701) (lf 2072701))) (node (node (lf 864779649745649816) (lf 1144021517937393688) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 16107552814) (lf 70922862567457) (lf 70922862567457)) (node (lf 140202699612375) (lf 7674728314962298044424) (lf 140202699612375) (lf 140202699612375)) (node (lf 14167680482238152835136) (lf 122058944790596) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 140752253354076) (lf 1204357)) (node (lf 11342766243) (lf 1144000076588236828) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 136352327729216) (lf 106115288670369) (lf 106115288670369)) (node (lf 12987084341976450596896) (lf 122054918258696) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 900812294652502148) (lf 3359031) (lf 8191246178216592326704) (lf 900812294652502148)) (node (lf 26941189316623) (lf 864790093830291508) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 9371783744745506291740) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 8191246158425383026700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910035) (lf 3490145) (lf 8191345269503022563398) (lf 1677910035)) (node (lf 1564857) (lf 1144030866671910996) (lf 1564857) (lf 1564857)) (node (lf 6107603027) (lf 7084360466799689891884) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 8781541969884674048014) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853224596) (lf 12483387450) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100906021021) (lf 136349911810076) (lf 139100906021021) (lf 139100906021021)) (node (lf 6376087635) (lf 78074452492296) (lf 6376087635) (lf 6376087635)) (node (lf 141304224719069) (lf 114359142055956) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 96767761055776) (lf 1409359877)) (node (lf 3825541129) (lf 783718703467708456) (lf 3825541129) (lf 3825541129)) (node (lf 1728707) (lf 16643981408) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 6936642381429482881036) (lf 7852630117) (lf 7852630117))) (node (node (lf 1216014782356905990) (lf 3440961) (lf 130853695766576) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 1144013270727770164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832771277) (lf 1144000075715575836) (lf 14832771277) (lf 14832771277)) (node (lf 132507192090855) (lf 129751768203276) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619768329) (lf 3211631) (lf 120960238452816) (lf 18143619768329)) (node (lf 8120639529) (lf 16107724896) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 9298059827641410191404) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040562678857908) (lf 140747018862606) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218043535) (lf 1966275) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 102265856147496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68725718556701) (lf 96766150443016) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023726687) (lf 96767761055776) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1105927) (lf 3424537) (lf 8191246169420499304480) (lf 1105927)) (node (lf 3288702989) (lf 878297596391964716) (lf 3288702989) (lf 3288702989)) (node (lf 98530627489893313900199942) (lf 6346391615862070296604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1612345298024710182) (lf 129751768203276) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 14161191059) (lf 3244363) (lf 129754989428796) (lf 14161191059)) (node (lf 106114751783085) (lf 107215269396544) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 7379562407478526738462) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 120955809267726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 3449251) (lf 9445804943405474496604) (lf 101715094446217)) (node (lf 12752224443) (lf 136355549110392) (lf 12752224443) (lf 12752224443)) (node (lf 134705007206549) (lf 1080969475362652206) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 7231844334202947633172) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528777241) (lf 900803497686532120) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 116559775957036) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 8707583853505326350344) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555359906676926) (lf 1441840) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1122313) (lf 3457321) (lf 129753110380576) (lf 1122313)) (node (lf 7315234829) (lf 1135001673426501676) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 7822194192156302082076) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 8191147079233580695564) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321931657363) (lf 3490135) (lf 120959433146436) (lf 86321931657363)) (node (lf 3825639445) (lf 131954818244680) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412361) (lf 900812290893873192) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011597390000) (lf 8781442890692871716878) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 51129237020685) (lf 3309953) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 16107372568) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711868617) (lf 76974940848136) (lf 16711868617) (lf 16711868617)) (node (lf 70926889492541) (lf 103364025614356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105563922088088) (lf 878296495806578716) (lf 105563922088088) (lf 105563922088088)) (node (lf 96718788228421268288241696) (lf 105565196386356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1144036915530088654) (lf 8707745983091911983112) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358969585) (lf 140750642741316) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 140752387571806) (lf 1204359)) (node (lf 11745419427) (lf 810734803673841694) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 125357748158536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 129751499767816) (lf 7181492323) (lf 7181492323))) (node (node (lf 147336437276676) (lf 3506487) (lf 8117504237917893689392) (lf 147336437276676)) (node (lf 7449468967) (lf 963869285632622644) (lf 7449468967) (lf 7449468967)) (node (lf 1679499) (lf 9371810766343270563868) (lf 1679499) (lf 1679499)) (node (lf 9298240007368016167084) (lf 8191291194421656813580) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838725143) (lf 3408231) (lf 9445723866517553774662) (lf 5838725143)) (node (lf 1564823) (lf 1035945571368353878) (lf 1564823) (lf 1564823)) (node (lf 6107586579) (lf 8412526040109193527340) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 114358739402766) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302559) (lf 13422911560) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 94568603549726) (lf 106115557073053) (lf 106115557073053)) (node (lf 14832853203) (lf 6493920521460625080328) (lf 14832853203) (lf 14832853203)) (node (lf 141304224522429) (lf 120956211920916) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 106501) (lf 3260687) (lf 7305757417884556427296) (lf 106501)) (node (lf 101716705222793) (lf 864783496760524840) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953868501719538221060) (lf 136354743648356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307497681093) (lf 8191020978444014092300) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96217938911367) (lf 3195205) (lf 107764756545596) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 954865384912748602) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480325) (lf 1117024659453181980) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 6936642382528994508814) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428900450345598996) (lf 3342703) (lf 8781650092559614853200) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 138551552344160) (lf 12416622745) (lf 12416622745)) (node (lf 12544308438262509764628) (lf 9371909854331165917228) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756607032) (lf 96766955749396) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 999903581619609750) (lf 16913031292) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592287) (lf 117659019165736) (lf 4362592287) (lf 4362592287)) (node (lf 12839492372788973043740) (lf 120955406614536) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985967) (lf 114359947362336) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 8117504229121800667168) (lf 1543626759)) (node (lf 892973) (lf 864785695783780396) (lf 892973) (lf 892973)) (node (lf 127007083520135) (lf 9297870667660967264284) (lf 127007083520135) (lf 127007083520135)) (node (lf 130857387704486) (lf 6936696424625011425292) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 46730922074131) (lf 3211601) (lf 8117459212916736180292) (lf 46730922074131)) (node (lf 132504104607919) (lf 1116998270033264704) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731087) (lf 1080958479843557416) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363537) (lf 140747018862606) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780617) (lf 3187075) (lf 8781713150650979549278) (lf 10805780617)) (node (lf 16778772667) (lf 139654083993726) (lf 16778772667) (lf 16778772667)) (node (lf 1540278906820018198) (lf 1080989266974900276) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980599003) (lf 8707583860102396117012) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756950164884652056) (lf 107212585041944) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 16107536428) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701855) (lf 96766150443016) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 108864268189756) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 7305757426680649449520) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 900815592314437678) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 9297933718055750565916) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 7305757406889440149516) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 3195229) (lf 122058944790596) (lf 99516339658901)) (node (lf 134702591025301) (lf 1144024265844047944) (lf 134702591025301) (lf 134702591025301)) (node (lf 184724396580942) (lf 131952670408744) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056437) (lf 8781496933888400261134) (lf 2056437) (lf 2056437))) (node (node (lf 88521223348365) (lf 10470121500) (lf 88521223348365) (lf 88521223348365)) (node (lf 33538661785629) (lf 92369446043676) (lf 33538661785629) (lf 33538661785629)) (node (lf 14295834777) (lf 7305541231908302716936) (lf 14295834777) (lf 14295834777)) (node (lf 114852675792889672658419772) (lf 8117450179329202356244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6778363945) (lf 864776899690758172) (lf 6778363945) (lf 6778363945)) (node (lf 106115691421873) (lf 16107601972) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144036915261587614) (lf 8191246156226359771144) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304224751809) (lf 129755660517446) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124345024) (lf 129756331606096) (lf 155653)) (node (lf 1315106070263595048) (lf 85771235885084) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 141300197744801) (lf 12483035194) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 114358336749576) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 110512261111941) (lf 3244337) (lf 8117450194722365145136) (lf 110512261111941)) (node (lf 1062952877965025420) (lf 1035923581135798318) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 936859236700815496) (lf 9297969746852769595420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845590572) (lf 8117450174931155845132) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136348821) (lf 3162463) (lf 130855037943876) (lf 117110136348821)) (node (lf 134152768102548) (lf 1026937272601968724) (lf 134152768102548) (lf 134152768102548)) (node (lf 114912791199944) (lf 9372062974519473537064) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859795) (lf 8781532962685419290638) (lf 1859795) (lf 1859795))) (node (node (lf 121508719763613) (lf 13087604776) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 109961632350236) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117010369560772760) (lf 8707493781512778776584) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224768237) (lf 8117459186528457113620) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597579) (lf 3293449) (lf 140753327095916) (lf 1597579)) (node (lf 8486285992611741450374) (lf 86870747512862) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 125358553464916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442787) (lf 7305550241306580729868) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907278172292) (lf 3522875) (lf 120958090969136) (lf 774704907278172292)) (node (lf 131403519221927) (lf 1035926879670681652) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 963856088607408156) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 8707854071681992327180) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3178861) (lf 129755660517446) (lf 10671546515)) (node (lf 3825639465) (lf 1144031962425442390) (lf 3825639465) (lf 3825639465)) (node (lf 14430134419) (lf 864785692898099244) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 9445723835731228196878) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 1138784) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971869) (lf 125354929586206) (lf 139100905971869) (lf 139100905971869)) (node (lf 1810525) (lf 8117233999950018412552) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 8781650059574266019860) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3522835) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 101166882300040) (lf 1026913083346157608) (lf 101166882300040) (lf 101166882300040)) (node (lf 7822338331541218279556) (lf 138555109113976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155788370116) (lf 103363488743436) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 927837191354310794) (lf 3162439) (lf 8707755018878469062716) (lf 927837191354310794)) (node (lf 35737416605737) (lf 1135009370007896122) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 7084306415907579953182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 8707529813608332689422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893333) (lf 3473779) (lf 8707863122861712195676) (lf 10268893333)) (node (lf 12416524441) (lf 1117018061242564708) (lf 12416524441) (lf 12416524441)) (node (lf 16443482325) (lf 9150611975841031946284) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 120956211920916) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022470681) (lf 756688309610414104) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 136350717116456) (lf 4228243487) (lf 4228243487)) (node (lf 1135028616763703500) (lf 140746616209416) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 140204578824415) (lf 140748226822176) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 8707854082677108604960) (lf 11208302727)) (node (lf 3288702989) (lf 1026915282369413164) (lf 3288702989) (lf 3288702989)) (node (lf 8486466157489704943750) (lf 7822176177757792567324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 87970325725196) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 3375445) (lf 9445624786226239815748) (lf 46732801155093)) (node (lf 864788446912544936) (lf 1144021520621748288) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966972615) (lf 7084387486198430908456) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 8781370833098833657870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888187405) (lf 3441021) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 1144052853146370172) (lf 68723839311931) (lf 68723839311931)) (node (lf 14430036119) (lf 9372062987713613070400) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 8117360107336654782484) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677910173) (lf 1134990678310223896) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222010401) (lf 102266258800686) (lf 35738222010401) (lf 35738222010401)) (node (lf 105784551419033653416149022) (lf 103363220307976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 108864805060676) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1161964988953313284) (lf 3195139) (lf 1802332) (lf 1161964988953313284)) (node (lf 3154452519) (lf 131951865454620) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 12885688384) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010313249) (lf 8707854069482969071624) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 900812293645844612) (lf 3424565) (lf 8781532981377116962864) (lf 900812293645844612)) (node (lf 4228259887) (lf 1144009972192886830) (lf 4228259887) (lf 4228259887)) (node (lf 876611) (lf 8412553052910864777244) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 8781532961585907662860) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 8191291226307494019142) (lf 7822230218758660702340)) (node (lf 516119) (lf 1135023663659057236) (lf 516119) (lf 516119)) (node (lf 131955422757064) (lf 1080959579623637036) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121131109) (lf 8191246159524894654478) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730829) (lf 13087653934) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021045) (lf 125354795368476) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376104027) (lf 6936615357632695353352) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180221) (lf 8781541973183208931348) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1144021518340046878) (lf 26940786663433) (lf 26940786663433)) (node (lf 811075) (lf 139652339056726) (lf 811075) (lf 811075)) (node (lf 7315693667) (lf 8781289767206029213708) (lf 7315693667) (lf 7315693667))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 8707863098672456384560) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 1116999922052169780) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 131951865102364) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 8707863078881247084556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642887) (lf 3309933) (lf 9445795924111591833670) (lf 14429642887)) (node (lf 4362543129) (lf 126453166162016) (lf 4362543129) (lf 4362543129)) (node (lf 51132995625029) (lf 9298023798844391161900) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 9445732842930482954254) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 15302418532) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 94569274638376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725987057749) (lf 8781316786604770230280) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 140747421515796) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 8707745996286051516448) (lf 13221601413)) (node (lf 1417261) (lf 1135014319756378152) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 7084324427007554584600) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 120955675049996) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5570207763) (lf 3375433) (lf 8781641074365243818044) (lf 5570207763)) (node (lf 1369129474381430824) (lf 954868683447631936) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449747535) (lf 1080958479172468766) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 107761669537806) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954912905) (lf 3375481) (lf 130856648556636) (lf 88520954912905)) (node (lf 8254890043) (lf 1144039659006836836) (lf 8254890043) (lf 8254890043)) (node (lf 16443416725) (lf 9372062976718496792620) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 130851816718356) (lf 8389615723) (lf 8389615723))) (node (node (lf 53328528793625) (lf 810731505138958360) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 102266124582956) (lf 12953575599) (lf 12953575599)) (node (lf 9298154428528259072156) (lf 8117288043145546956808) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153061709118554302) (lf 114361021104176) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8707863089876363362336) (lf 13355835527)) (node (lf 59926672416781) (lf 131954482970668) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 6641602571436743295004) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 7305703363693911605260) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371656237074) (lf 3359063) (lf 8707800059272789360708) (lf 83418980840616371656237074)) (node (lf 1080969475564880040) (lf 109964249792584) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14966972559) (lf 9298023796645367906344) (lf 14966972559) (lf 14966972559)) (node (lf 1085498367919390896) (lf 8117360104038119899150) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51129505521677) (lf 3408255) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 94568200896536) (lf 33539064438813) (lf 33539064438813)) (node (lf 14430150857) (lf 1144052852273938528) (lf 14430150857) (lf 14430150857)) (node (lf 68727732019293) (lf 8781442893991406600212) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521290514584) (lf 756690508633669660) (lf 88521290514584) (lf 88521290514584)) (node (lf 70922862469153) (lf 138550143057966) (lf 70922862469153) (lf 70922862469153)) (node (lf 122610245099679) (lf 8117450172732132589576) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002361) (lf 1605700) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1818718) (lf 1335429)) (node (lf 11745435815) (lf 1144021518205829148) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 138551351017536) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 8707863076682223829000) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3408183) (lf 108863462883376) (lf 1155211)) (node (lf 34637904994319) (lf 878307492533633076) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679555) (lf 864776896805077020) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 108861046964236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 3514795) (lf 120959567364166) (lf 2080579607)) (node (lf 1515687) (lf 117657073090646) (lf 1515687) (lf 1515687)) (node (lf 5704933395) (lf 7379508371979579588652) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 9445624756539425865742) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282853224588) (lf 13087752250) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557138605) (lf 138548935098396) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255168603) (lf 8781289765007005958152) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719037) (lf 8781587009179482718228) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 73733) (lf 3162383) (lf 8707655924293503942688) (lf 73733)) (node (lf 31339370061833) (lf 810740301231980584) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 16912449632) (lf 1859779) (lf 1859779)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637))) (node (node (lf 1216014783430647814) (lf 3522881) (lf 140749300564016) (lf 1216014783430647814)) (node (lf 1071953480082833550) (lf 1144021519816441908) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 9150611967044938924060) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735787) (lf 130851279847436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18143619751945) (lf 3260783) (lf 8707854109065387671632) (lf 18143619751945)) (node (lf 8120639513) (lf 136348770959456) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045589) (lf 954857685445673004) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 8781713106670514438158) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 16644137080) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441861204) (lf 107761266884616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14093889002893577404478) (lf 103364830920736) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 108862389141536) (lf 1006706695)) (node (lf 7315267629) (lf 810742500255236140) (lf 7315267629) (lf 7315267629)) (node (lf 98531217785703672605851654) (lf 7895918118056491204636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 130851279847436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 115458788458643) (lf 3293515) (lf 130854501072956) (lf 115458788458643)) (node (lf 132503030849709) (lf 1026926277485690944) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302181903) (lf 7822284265248361283614) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363565) (lf 122055320911886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876937) (lf 3473785) (lf 129757271130206) (lf 10268876937)) (node (lf 137451705696443) (lf 136355549569144) (lf 137451705696443) (lf 137451705696443)) (node (lf 9003002017000365523092) (lf 131953073061934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 7674566191972782178324) (lf 8255135803) (lf 8255135803))) (node (node (lf 53330676293661) (lf 954846693215076376) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 117659287601196) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034719) (lf 7231916385199915925512) (lf 53332690034719) (lf 53332690034719)) (node (lf 2105473) (lf 129754184122416) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 130852622024736) (lf 40134926082057)) (node (lf 59927477723149) (lf 1144008872681259052) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 774704904257503260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 96766418878476) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 3539287) (lf 8707854102468317904964) (lf 99516071190675)) (node (lf 4094074901) (lf 131954818703432) (lf 4094074901) (lf 4094074901)) (node (lf 1513262256791076936) (lf 9150485872852442087464) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 7305757407988951777294) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569877) (lf 94567328669740) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 136349643374616) (lf 35738221977629) (lf 35738221977629)) (node (lf 14430052505) (lf 5903588682303826657288) (lf 14430052505) (lf 14430052505)) (node (lf 70926889361469) (lf 8781496937186935144468) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105563922071704) (lf 810733704162213916) (lf 105563922071704) (lf 105563922071704)) (node (lf 96718788228421268288176160) (lf 109963242962996) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1004422578034032798) (lf 8781532959386884407304) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358969537) (lf 120959567364166) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1933420) (lf 1335431)) (node (lf 15503515811) (lf 864777999202385950) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 16107765832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 130851011411976) (lf 15504023779) (lf 15504023779))) (node (node (lf 147337511018500) (lf 3522871) (lf 8191291214212866113584) (lf 147337511018500)) (node (lf 7449600047) (lf 98965375418420) (lf 7449600047) (lf 7449600047)) (node (lf 1695939) (lf 954848889352650780) (lf 1695939) (lf 1695939)) (node (lf 8855504637150434525356) (lf 114358605185036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893331) (lf 3424615) (lf 122059079008326) (lf 10268893331)) (node (lf 1368215) (lf 131955757768790) (lf 1368215) (lf 1368215)) (node (lf 14430150867) (lf 9297969755648862617644) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 8781587005880947834894) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 13423370312) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472877) (lf 95668115193886) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846135515) (lf 6936642379230459625480) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 8781641052375011262484) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 8117414157129253093408) (lf 4630618117)) (node (lf 101166882300070) (lf 954855489308098600) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940559313576148996) (lf 138553766936676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134706081079493) (lf 81373255860236) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 113811198828687) (lf 3227973) (lf 8781532987974186729532) (lf 113811198828687)) (node (lf 1450033) (lf 963872584167505978) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 1144046257217454108) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 7231790287708884205582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 129756331606096) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 139647305891936) (lf 16711622837) (lf 16711622837)) (node (lf 14832804051) (lf 1026915279752134700) (lf 14832804051) (lf 14832804051)) (node (lf 206716307144760) (lf 103364025614356) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 999903581619609742) (lf 17046790270) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523358271) (lf 11275075624) (lf 8523358271) (lf 8523358271)) (node (lf 12839492374438441811996) (lf 122054918258696) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358985951) (lf 120957017227296) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617368583) (lf 3178785) (lf 8191291205416773091360) (lf 2617368583)) (node (lf 4094009357) (lf 954857688331354156) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489772093634) (lf 9371657643955939688476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 127008761233574) (lf 7231844329804901122060) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 46731190509587) (lf 3244369) (lf 8191246189211708604484) (lf 46731190509587)) (node (lf 106114751766697) (lf 1116999922857476160) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448519) (lf 1080959579355201576) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363505) (lf 6936696425724523053070) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416458905) (lf 3219847) (lf 9445804944504986124382) (lf 12416458905)) (node (lf 1548349) (lf 139654084452478) (lf 1548349) (lf 1548349)) (node (lf 14967038163) (lf 131954281021504) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 8781370836397368541204) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756967207516225564) (lf 1026904287253135384) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 136350985551916) (lf 17114325151) (lf 17114325151)) (node (lf 52232909938719) (lf 8707655911099364409352) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023808609) (lf 120958896275516) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 103365904662576) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 954858787842981934) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 1080959578549895196) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 8117414146134136815628) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525703317) (lf 3244381) (lf 8707863109667572662340) (lf 117108525703317)) (node (lf 134702859460757) (lf 1144024269602144328) (lf 134702859460757) (lf 134702859460757)) (node (lf 184724396580936) (lf 1116985074618466344) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007267) (lf 7305793436785970806798) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638229) (lf 13087506460) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810925) (lf 94568469331996) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711852185) (lf 7674476113383164837896) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658288700) (lf 107762072190996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3557105669) (lf 900805696709787676) (lf 3557105669) (lf 3557105669)) (node (lf 106115691421857) (lf 136351522422836) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051153) (lf 108860778528776) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224686273) (lf 130855172161606) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 548869) (lf 1157564758855909568) (lf 130855843250256) (lf 548869)) (node (lf 1315106069726691332) (lf 107212853477404) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 106115557171377) (lf 16107651130) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010329633) (lf 8781587002582412951560) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 110512261243017) (lf 3309873) (lf 8191237171017337569328) (lf 110512261243017)) (node (lf 129754989961356) (lf 131953073414190) (lf 129754989961356) (lf 129754989961356)) (node (lf 745551) (lf 7084387479601361141788) (lf 745551) (lf 745551)) (node (lf 1639378441399468076) (lf 8191237151226128269324) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 140750642741316) (lf 6641530511650192507012)) (node (lf 134153036538004) (lf 1035944471856726100) (lf 134153036538004) (lf 134153036538004)) (node (lf 1080978823360118984) (lf 9372080988917983051816) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 137455329886418) (lf 9445615749340171108366) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 103914386137229) (lf 11543863340) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 116558702215196) (lf 106115557187757) (lf 106115557187757)) (node (lf 136353804779672) (lf 8781280757807751200776) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224768221) (lf 8191246162823429537812) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335443) (lf 3326217) (lf 140753461313646) (lf 1335443)) (node (lf 1384489) (lf 107212987695134) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 16107864148) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 8117206980551277395980) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095354028164) (lf 3195197) (lf 8707854091473201627184) (lf 918820095354028164)) (node (lf 105015240155279) (lf 131953476067380) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 9298122869240100470812) (lf 1925315) (lf 1925315)) (node (lf 69826438324327) (lf 8781641047976964751372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429642899) (lf 3195245) (lf 130855172161606) (lf 14429642899)) (node (lf 3825639449) (lf 1144031966183538774) (lf 3825639449) (lf 3825639449)) (node (lf 14698569875) (lf 8412580083304722071596) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 122055320911886) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550765582) (lf 786499) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 16107421726) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725987057755) (lf 8191020976244990836744) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 9445732846229017837588) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 8117450185926272122912) (lf 10000343173)) (node (lf 3959808045) (lf 1026927928699289640) (lf 3959808045) (lf 3959808045)) (node (lf 8412634141899923931268) (lf 139654620758136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 107761535320076) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7600842271574514024582) (lf 3211591) (lf 8781541995173441486908) (lf 7600842271574514024582)) (node (lf 11215908654132681343016) (lf 1144016569262653498) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695823) (lf 7379454321087469649950) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 8781316789903305113614) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520954929289) (lf 3506547) (lf 8781650099156684619868) (lf 88520954929289)) (node (lf 16711622825) (lf 1117018065000661092) (lf 16711622825) (lf 16711622825)) (node (lf 14832803989) (lf 9371972904725949218860) (lf 14832803989) (lf 14832803989)) (node (lf 140754200461496) (lf 122055723565076) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 35736342749213) (lf 774702708119928856) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 138549740404776) (lf 8523341871) (lf 8523341871)) (node (lf 995415378645057692) (lf 6493974564656153624584) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 140204578824383) (lf 103365904662576) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 8781641058972081029152) (lf 13355786375)) (node (lf 7315267629) (lf 1026927928967725100) (lf 7315267629) (lf 7315267629)) (node (lf 1646665) (lf 756690505747988508) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 8707583855704349605900) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801187861) (lf 3391829) (lf 8117504248913009967172) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 954873081494143048) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040714439) (lf 9297996775047603634216) (lf 16040714439) (lf 16040714439)) (node (lf 141303419117745) (lf 7231916388498450808846) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 33537319477269) (lf 3539325) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 1144052856904466556) (lf 33539064504365) (lf 33539064504365)) (node (lf 122609976631495) (lf 9372081002112122585152) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846119099) (lf 8191147083631627206676) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1135014318682636312) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 105564793733166) (lf 35738221944865) (lf 35738221944865)) (node (lf 105785658228184424664121374) (lf 8781496930589865377800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 114362363281476) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 129757136912476) (lf 1106053)) (node (lf 6912548903) (lf 131954482839580) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 125357211287616) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010214945) (lf 8781641045777941495816) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 7379454317793297612932) (lf 3506485) (lf 7674737344151785357360) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 837768496066019380) (lf 3288719375) (lf 3288719375)) (node (lf 876635) (lf 9150422815860589019164) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 7674737324360576057356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 114362497499206) (lf 7822230220957683957892)) (node (lf 319511) (lf 1135023667417153620) (lf 319511) (lf 319511)) (node (lf 1728595) (lf 9371729710346070769708) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 108861181181966) (lf 8121131093) (lf 8121131093))) (node (node (lf 846764701413179532) (lf 12080734260) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103916399599773) (lf 126454307012636) (lf 103916399599773) (lf 103916399599773)) (node (lf 6241869907) (lf 7231763262812585050120) (lf 6241869907) (lf 6241869907)) (node (lf 139105067049149) (lf 9445624759837960749076) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3260685) (lf 8117360113933724549152) (lf 1089541)) (node (lf 3825606697) (lf 774711504212951080) (lf 3825606697) (lf 3825606697)) (node (lf 1614019) (lf 15301640288) (lf 1614019) (lf 1614019)) (node (lf 6778806341) (lf 81373255860236) (lf 6778806341) (lf 6778806341))) (node (node (lf 1171471) (lf 3375425) (lf 8781650074967428808752) (lf 1171471)) (node (lf 131404458745999) (lf 1135006071473012788) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634058124478226382986) (lf 1116978477548699676) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 8781650055176219508748) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 9445804931310846591046) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 126456924258400) (lf 8120705081) (lf 8120705081)) (node (lf 51132995624981) (lf 9371810775139363586092) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326799) (lf 15436636262) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401632412) (lf 95668786282536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332555767837) (lf 9445399573259522048008) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872510601273245884) (lf 8781713109969049321492) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 8781532972581023940640) (lf 13221666949)) (node (lf 401453) (lf 1144006673658003496) (lf 401453) (lf 401453)) (node (lf 56630687899719) (lf 774702705234247704) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 122055186694156) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1234031379352813587) (lf 3162443) (lf 122058407919676) (lf 1234031379352813587)) (node (lf 1369129474381414440) (lf 963875882702389312) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465167) (lf 9371720695450234617886) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762365821102) (lf 108861181181966) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715631349909) (lf 3408249) (lf 140752253354076) (lf 101715631349909)) (node (lf 1414197357364871227) (lf 1144039662764933220) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 134705007206597) (lf 9372080991117006307372) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 140747421515796) (lf 8389615707) (lf 8389615707))) (node (node (lf 53330676293663) (lf 837753102903230488) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 1135028616360984732) (lf 8191075019440519381000) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 1153061709118423230) (lf 120958090969136) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355901063) (lf 3375401) (lf 8781650066171335786528) (lf 13355901063)) (node (lf 4094009357) (lf 1116987274916986924) (lf 4094009357) (lf 4094009357)) (node (lf 44535120437257) (lf 6862963500321660567580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7674638245168773726220) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3408215) (lf 9445669822222513602628) (lf 83418980840616371454885892)) (node (lf 1080969475564863656) (lf 1026930675532202056) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16040714383) (lf 9371810772940340330536) (lf 16040714383) (lf 16040714383)) (node (lf 9445818464107209818288) (lf 8191147080333092323342) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 51131384602653) (lf 3441023) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 98966247473176) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711868629) (lf 1135039062794535012) (lf 16711868629) (lf 16711868629)) (node (lf 68727731888189) (lf 7231970434992514236436) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 864779649745649816) (lf 878294296783290396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96716463925156082222497824) (lf 139649654702126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699612319) (lf 8191237149027105013768) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002353) (lf 129755526299716) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 129757271130206) (lf 1597573)) (node (lf 11342766215) (lf 774706006654812190) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 139650862661696) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 8781650052977196253192) (lf 6913040483) (lf 6913040483))) (node (node (lf 1171595) (lf 3424567) (lf 8781541988576371720240) (lf 1171595)) (node (lf 61026184060943) (lf 900818890849321012) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794253) (lf 1080969474154692636) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838675991) (lf 3457381) (lf 8707854103567829532742) (lf 5838675991)) (node (lf 1515671) (lf 117660831187030) (lf 1515671) (lf 1515671)) (node (lf 6107619411) (lf 7822230229749414133804) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 8117504219226196017166) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282651824268) (lf 12886040640) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557138589) (lf 139648446742556) (lf 106115557138589) (lf 106115557138589)) (node (lf 12765696389844770185298) (lf 81372987424776) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 141304224653533) (lf 9445669795834234535956) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 8781442900588476366880) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 878300894658461736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 17046683744) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 7305577262904345001996) (lf 7852564549) (lf 7852564549))) (node (node (lf 1216014783430770703) (lf 3547567) (lf 7305793462074738245692) (lf 1216014783430770703)) (node (lf 1071961176731410574) (lf 878307492936286266) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 9298185919634883772444) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735783) (lf 140746884644876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31338296188937) (lf 3285391) (lf 8781641085360360095824) (lf 31338296188937)) (node (lf 12953526453) (lf 136352529055840) (lf 12953526453) (lf 12953526453)) (node (lf 12544308438262509879316) (lf 9298113870836938735660) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716776947828) (lf 9445804900524521013262) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 855771900802154638) (lf 16644595832) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592315) (lf 109962437656616) (lf 4362592315) (lf 4362592315)) (node (lf 12839366271999406669852) (lf 108860778528776) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14093889002893577273406) (lf 107762877497376) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1543577607) (lf 3522841) (lf 8781541979780278698016) (lf 1543577607)) (node (lf 499757) (lf 878300894926897196) (lf 499757) (lf 499757)) (node (lf 98531217821735768159698950) (lf 711654509474201628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 140746884644876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3342667) (lf 140750105870396) (lf 1220629)) (node (lf 106114751783081) (lf 1026927930309902400) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 8412580075608140677150) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107217) (lf 1163278) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393365) (lf 3506553) (lf 130856782774366) (lf 12416393365)) (node (lf 137451705696443) (lf 138554572365948) (lf 137451705696443) (lf 137451705696443)) (node (lf 1761367) (lf 1144046258425413678) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 8117288049742616723476) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293657) (lf 963853892469833752) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 11543511084) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 8117360100739585015816) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 130853695766576) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 140748226822176) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 1144021519279570988) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 8412490002516081475612) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 8707655913298387664908) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670547) (lf 3490139) (lf 8781641078763290329156) (lf 117108525670547)) (node (lf 11363716799950966136852) (lf 1135017066589290568) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1513262256791076936) (lf 954855486422417448) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 811091) (lf 8191201123528620867598) (lf 811091) (lf 811091))) (node (node (lf 51131384569869) (lf 10201686040) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 138548666662936) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711868569) (lf 6493884492663606050824) (lf 16711868569) (lf 16711868569)) (node (lf 68727329366109) (lf 7305793440084505690132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15167963299) (lf 878300893853155356) (lf 15167963299) (lf 15167963299)) (node (lf 96718788228421268019740704) (lf 12080382004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1144036915530088606) (lf 9445615746041636225032) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358904001) (lf 122059079008326) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1949806) (lf 1597575)) (node (lf 11745419399) (lf 900806796221415454) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 138551887888456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772459235) (lf 140746616209416) (lf 15772459235) (lf 15772459235))) (node (node (lf 147337511141389) (lf 3359035) (lf 114361021104176) (lf 147337511141389)) (node (lf 7449468943) (lf 107214464090164) (lf 7449468943) (lf 7449468943)) (node (lf 1794255) (lf 8412670146501176623132) (lf 1794255) (lf 1794255)) (node (lf 9298240007368015970476) (lf 8707800028486463782924) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671562903) (lf 3457383) (lf 8707863110767084290118) (lf 10671562903)) (node (lf 104465954029718) (lf 131955758227542) (lf 104465954029718) (lf 104465954029718)) (node (lf 14698586323) (lf 7084387488397454164012) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 8191345238716696985614) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121423) (lf 14228217940) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472861) (lf 105563719991326) (lf 139101174472861) (lf 139101174472861)) (node (lf 14967070931) (lf 7231790284410349322248) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527037) (lf 9445723839029763080212) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 172037) (lf 3326223) (lf 103364830920736) (lf 172037)) (node (lf 96768366002312) (lf 954870334661230632) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953940565910645915652) (lf 16644964472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820260036) (lf 9445399575458545303564) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 783713206178758790) (lf 3260741) (lf 9445615774628938547260) (lf 783713206178758790)) (node (lf 26941189365801) (lf 102263910301754) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906611405) (lf 9298275991627431346204) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485287) (lf 8117234003248553295886) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10330428900450345598984) (lf 3359091) (lf 130855843250256) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 139651063988320) (lf 12953526441) (lf 12953526441)) (node (lf 14295916741) (lf 131952938844204) (lf 14295916741) (lf 14295916741)) (node (lf 206716776947768) (lf 107762072190996) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 8191210140627843072142) (lf 17047249022) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 125355600674856) (lf 4228341807) (lf 4228341807)) (node (lf 121510733455517) (lf 1114120) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358887647) (lf 1310752) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3211553) (lf 114359947362336) (lf 4764852231)) (node (lf 7315365933) (lf 954870334929666092) (lf 7315365933) (lf 7315365933)) (node (lf 7896134315035445444742) (lf 6346436651858344083484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857387475110) (lf 7674566187574735667212) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 46732801122323) (lf 3260753) (lf 108864805060676) (lf 46732801122323)) (node (lf 132503030833321) (lf 1135012668542779456) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966989007) (lf 7084360464600666636328) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 8191075022739054264334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393353) (lf 3375485) (lf 130857722298476) (lf 12416393353)) (node (lf 35738222026805) (lf 1135043454868357240) (lf 35738222026805) (lf 35738222026805)) (node (lf 14430134471) (lf 1144019866924875840) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 7231916391796985692180) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225560) (lf 1035911486507892760) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9371810785588751483038) (lf 138550008840236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451359) (lf 8781442887394336833544) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808577) (lf 1540156) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657170948) (lf 3440943) (lf 8707709976285125509168) (lf 9740205152083657170948)) (node (lf 103365905588364) (lf 963865987097739310) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912455598217) (lf 6862999529118679597084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441399517284) (lf 103363488743436) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190661) (lf 3277149) (lf 8781650085962545086532) (lf 99516071190661)) (node (lf 103366442524820) (lf 963886877818667092) (lf 103366442524820) (lf 103366442524820)) (node (lf 132505178595529) (lf 1134999473396383784) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 8117450176030667472910) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682645) (lf 10604339230) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 98966515908636) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711753881) (lf 8117197971152999383048) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672121417788) (lf 8707745989688981749780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6778429481) (lf 900827138327379996) (lf 6778429481) (lf 6778429481)) (node (lf 141300197744829) (lf 138550545711156) (lf 141300197744829) (lf 141300197744829)) (node (lf 70925010329693) (lf 8707754990291166740488) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956250817) (lf 120960238452816) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344281792) (lf 140751448047696) (lf 155655)) (node (lf 1315106070263562244) (lf 1026906486276390940) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 106115557171361) (lf 136351925076026) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010313297) (lf 8191345235418162102280) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 756688309476966532) (lf 3375413) (lf 107763951239216) (lf 756688309476966532)) (node (lf 1062952877965025420) (lf 131953072824366) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 7822257242551085383708) (lf 876623) (lf 876623)) (node (lf 139104396091627) (lf 107761535320076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 9445804930211334963268) (lf 7822122132367603810436)) (node (lf 516153) (lf 131955623551060) (lf 516153) (lf 516153)) (node (lf 131955422773452) (lf 6862972516317008347180) (lf 131955422773452) (lf 131955422773452)) (node (lf 2007157) (lf 7674737325460087685134) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 13087637548) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 117658213859356) (lf 106115557187741) (lf 106115557187741)) (node (lf 136353670561944) (lf 9445363544462503018504) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224768189) (lf 108861583835156) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597587) (lf 3178765) (lf 7231916398394055458848) (lf 1597587)) (node (lf 3288670247) (lf 1134993976845107230) (lf 3288670247) (lf 3288670247)) (node (lf 581699) (lf 138552693194836) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8190993956846249820172) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3309885) (lf 8781641067768174051376) (lf 918828891447050372)) (node (lf 131404458762415) (lf 131954483036212) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 9371909845535072895004) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 9445723834631716569100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546503) (lf 3244397) (lf 140750776959046) (lf 10671546503)) (node (lf 8120639541) (lf 125353654517856) (lf 8120639541) (lf 8120639541)) (node (lf 8043744303020015894674) (lf 1080969475228434476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 8707863079980758712334) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357582479) (lf 1597536) (lf 88521357582479) (lf 88521357582479)) (node (lf 7084401006900703232156) (lf 136350046027806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 51133398294557) (lf 81372987424776) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 129752305074196) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3227925) (lf 8191237162221244547104) (lf 13221568645)) (node (lf 163834346455084) (lf 131952670761000) (lf 163834346455084) (lf 163834346455084)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134156258156740) (lf 108861046964236) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1204243) (lf 3227975) (lf 114361826410556) (lf 1204243)) (node (lf 1369121227842879528) (lf 1144021520219095098) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465223) (lf 7895981169550786134046) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017742) (lf 96766553096206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805780631) (lf 3539315) (lf 9445732885811436437596) (lf 10805780631)) (node (lf 16711622809) (lf 1135032459752079460) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1144046258291195948) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 1212436) (lf 2056315) (lf 2056315))) (node (node (lf 53328528793629) (lf 878296495538143256) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 139649252048936) (lf 8523341855) (lf 8523341855)) (node (lf 1135028616763703452) (lf 7231844327605877866504) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 140203773386943) (lf 107763951239216) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 9445723845626832846880) (lf 10134610055)) (node (lf 33538393350157) (lf 1035935128222482476) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453701) (lf 1080956280014962716) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 6936768482219049484300) (lf 893035) (lf 893035))) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 8191291225207982391364) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 963880280748900424) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893165199) (lf 864783493874843688) (lf 13893165199) (lf 13893165199)) (node (lf 1153054011731837136) (lf 7305703364793423233038) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 51129505521685) (lf 3359103) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504349) (lf 85772107743256) (lf 33539064504349) (lf 33539064504349)) (node (lf 122609976533143) (lf 139654083887200) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034554964132026) (lf 96766955749396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 1143997877564981272) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567473) (lf 11677728814) (lf 70922862567473) (lf 70922862567473)) (node (lf 105785658228184424395685918) (lf 7305793433487435923464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926620958785) (lf 120959433146436) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 130856648556636) (lf 1138821)) (node (lf 6912598055) (lf 1134992877333479452) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 16107700288) (lf 141300197728417) (lf 141300197728417)) (node (lf 12987084341976450695200) (lf 9445723832432693313544) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900812294652502150) (lf 3522869) (lf 8117459201921619902512) (lf 900812294652502150)) (node (lf 7449485359) (lf 878304193998700596) (lf 7449485359) (lf 7449485359)) (node (lf 1486246157188972610) (lf 9297996768450533867548) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091621) (lf 8117459182130410602508) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 8781587036667273412678) (lf 7822230220957885309060)) (node (lf 1396149973103722518) (lf 1144030862913814612) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 5839167571) (lf 6862999537914772619308) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8707754993589701623822) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889489035404) (lf 13087703092) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 139100906021037) (lf 16107405340) (lf 139100906021037) (lf 139100906021037)) (node (lf 8255152219) (lf 8190993954647226564616) (lf 8255152219) (lf 8255152219)) (node (lf 141304224719085) (lf 8117504222524730900500) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3293453) (lf 8191147090228696973344) (lf 872488965)) (node (lf 3288670217) (lf 878296496611885096) (lf 3288670217) (lf 3288670217)) (node (lf 1630403) (lf 1966176) (lf 1630403) (lf 1630403)) (node (lf 64328745918533) (lf 5903624713299868942348) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1215997190170861574) (lf 3408193) (lf 129754184122416) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 1135014320561684532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432133) (lf 1134992876326617116) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538181550126) (lf 9445732841830971326476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1253401) (lf 3162479) (lf 8191345275000580702288) (lf 1253401)) (node (lf 3825541145) (lf 16107266144) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 1080973873275011116) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365609119) (lf 1966219) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298010295745849426076) (lf 98967321215016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68725987057693) (lf 87970057289736) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 9445804903823055896596) (lf 2089087) (lf 2089087)))) (node (node (node (lf 882786900221427845) (lf 3408153) (lf 9445615759235775758368) (lf 882786900221427845)) (node (lf 4094042157) (lf 783720902490964012) (lf 4094042157) (lf 4094042157)) (node (lf 56630687948871) (lf 8412490000317058220056) (lf 56630687948871) (lf 56630687948871)) (node (lf 1612349146651181094) (lf 1146892) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 10134659219) (lf 3195211) (lf 8781650081564498575420) (lf 10134659219)) (node (lf 97318524526761) (lf 105562445185088) (lf 97318524526761) (lf 97318524526761)) (node (lf 6375989319) (lf 1080959578684112926) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 114358739402766) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780629) (lf 3424633) (lf 8781713149551467921500) (lf 10805780629)) (node (lf 138001528627387) (lf 1135033559263707238) (lf 138001528627387) (lf 138001528627387)) (node (lf 121510330671253) (lf 864786792409727022) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 6936696429023057936404) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342732825) (lf 864774700667502616) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 109962706092076) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 87970057289736) (lf 1826911) (lf 1826911)) (node (lf 1153061708313116862) (lf 122057602613296) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 9445732852826087604256) (lf 13356032135)) (node (lf 7315365933) (lf 1116999921515298860) (lf 7315365933) (lf 7315365933)) (node (lf 1477224663142154308) (lf 7084324429206577840156) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906726115) (lf 8117360102938608271372) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3473751) (lf 8191345268403510935620) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 1035937874786959432) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7822320299542938452008) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 96766553096206) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 33537050976269) (lf 3506559) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 109961363914776) (lf 68723570860061) (lf 68723570860061)) (node (lf 14430150809) (lf 9372081032898448162936) (lf 14430150809) (lf 14430150809)) (node (lf 70926889492573) (lf 8117414150532183326740) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105563922088092) (lf 774704907143184412) (lf 105563922088092) (lf 105563922088092)) (node (lf 96718788228421268288241712) (lf 102266661453876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140202699579551) (lf 107761266884616) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 130855037943876) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 130856782774366) (lf 1138823)) (node (lf 15503532199) (lf 878296495940796446) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 13422559304) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 9445732839631948070920) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3473719) (lf 9445624775231123537968) (lf 1155085)) (node (lf 3154436111) (lf 954862086377865268) (lf 3154436111) (lf 3154436111)) (node (lf 1925325) (lf 9298023790048298139676) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167116) (lf 8117504218126684389388) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838659603) (lf 3359079) (lf 8781641079862801956934) (lf 5838659603)) (node (lf 1564839) (lf 1026938372113596502) (lf 1564839) (lf 1564839)) (node (lf 5839151123) (lf 810742497369554988) (lf 5839151123) (lf 5839151123)) (node (lf 7852564565) (lf 8191291195521168441358) (lf 7852564565) (lf 7852564565))) (node (node (lf 8117414157133615890572) (lf 13087801408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472885) (lf 92369580261406) (lf 139101174472885) (lf 139101174472885)) (node (lf 14967087323) (lf 5903624711100845686792) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653501) (lf 8191345242015231868948) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 7231970441589584003104) (lf 1409392645)) (node (lf 97318121824393) (lf 837761898996252712) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 16107995236) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426180) (lf 8117234002149041668108) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9961593105864873598982) (lf 3178821) (lf 8117450201319434911804) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 900822189384204346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 9371972895929856196636) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 81373390077966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 122059750096976) (lf 10330320810210796666888)) (node (lf 12416622761) (lf 138547794247776) (lf 12416622761) (lf 12416622761)) (node (lf 12544308434414017740820) (lf 963864884700430380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693423836756607032) (lf 87970862596116) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 999887088878010510) (lf 16912572540) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362592303) (lf 116559507521576) (lf 4362592303) (lf 4362592303)) (node (lf 12839492374438441861148) (lf 114358336749576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14093884496544365527102) (lf 108862389141536) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 9445624766435030515744) (lf 4764803079)) (node (lf 368653) (lf 878304193461829676) (lf 368653) (lf 368653)) (node (lf 127008023060679) (lf 8412426952121298173980) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857387704518) (lf 6493974566855176880140) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 15944596496403) (lf 3178833) (lf 7674737355146901635140) (lf 15944596496403)) (node (lf 132503030849705) (lf 131954281373760) (lf 132503030849705) (lf 132503030849705)) (node (lf 6375989263) (lf 774711501327269928) (lf 6375989263) (lf 6375989263)) (node (lf 132507192107185) (lf 129751902421006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349897) (lf 3539321) (lf 140752387571806) (lf 101715631349897)) (node (lf 16778756283) (lf 138554572824700) (lf 16778756283) (lf 16778756283)) (node (lf 1540282755446358038) (lf 131953475715124) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980599019) (lf 87970862596116) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625612834976808796184) (lf 83572212629528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 125355869110316) (lf 12819226783) (lf 12819226783)) (node (lf 53332690001951) (lf 8191147077034557440008) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841377) (lf 107764756545596) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205143286557491204) (lf 3244331) (lf 8781713116566119088160) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 810743599766863918) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 9150359765465805717532) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126030764565946594) (lf 7231970430594467725324) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 86321931657349) (lf 3178845) (lf 9445723865418042146884) (lf 86321931657349)) (node (lf 103916265447573) (lf 1135017070347386952) (lf 103916265447573) (lf 103916265447573)) (node (lf 184723389923400) (lf 9298113868637915480104) (lf 184723389923400) (lf 184723389923400)) (node (lf 1666398940121808978) (lf 103363622961166) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10478164998020239958036) (lf 13087473688) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723839311901) (lf 86871887822876) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711852233) (lf 7231754255613330292744) (lf 16711852233) (lf 16711852233)) (node (lf 68726792364093) (lf 7674728321559367811092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3557138473) (lf 878304192388087836) (lf 3557138473) (lf 3557138473)) (node (lf 96718788228420168508112928) (lf 125356405981236) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1144036915530023070) (lf 8117459179931387346952) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304224751857) (lf 1622086) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 2097280) (lf 1204363)) (node (lf 15503581351) (lf 954849991749959710) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 139651399532616) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 9445804897225986129928) (lf 15772475619) (lf 15772475619))) (node (node (lf 1206988891270258692) (lf 3391803) (lf 8781587024572645507120) (lf 1206988891270258692)) (node (lf 91277957943850287122137102) (lf 1026919680415924276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925327) (lf 9150539909450900865052) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 8191345237617185357836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893319) (lf 3506535) (lf 8781650087062056714310) (lf 10268893319)) (node (lf 1515577) (lf 1135024763170685014) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 8412553061706957799468) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 120955809267726) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 14228676692) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996946589) (lf 117658348077086) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846151899) (lf 7305577260705321746440) (lf 16846151899) (lf 16846151899)) (node (lf 139104664395965) (lf 122055723565076) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3358995) (lf 8781496943784004911136) (lf 4630683653)) (node (lf 101166412513416) (lf 92368305651752) (lf 101166412513416) (lf 101166412513416)) (node (lf 125908377215173) (lf 16913399932) (lf 125908377215173) (lf 125908377215173)) (node (lf 134156258156770) (lf 87970325725196) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 927828394254614662) (lf 3293509) (lf 8191246184813662093372) (lf 927828394254614662)) (node (lf 35737416622125) (lf 1035930178205564986) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 9372062967922403770396) (lf 14832738445) (lf 14832738445)) (node (lf 131407411994799) (lf 8191020979543525720078) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428900450345582600) (lf 3391859) (lf 140751448047696) (lf 10330428900450345582600)) (node (lf 12953526425) (lf 131956697292900) (lf 12953526425) (lf 12953526425)) (node (lf 121510330785989) (lf 1135001672419639340) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018101) (lf 108861583835156) (lf 17249018101) (lf 17249018101))) (node (node (lf 999903581552427150) (lf 878287699444989976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 126455112319016) (lf 4228341791) (lf 4228341791)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887615) (lf 129753110380576) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 8191345248612301635616) (lf 9597689991)) (node (lf 7315234829) (lf 94567328907308) (lf 7315234829) (lf 7315234829)) (node (lf 8486430125394151096454) (lf 6862945485923151052828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 8117288045344570212364) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004497941) (lf 3293521) (lf 8707755023276515573828) (lf 29139004497941)) (node (lf 132504104607917) (lf 1135014321366990912) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730831) (lf 810740298346299432) (lf 16040730831) (lf 16040730831)) (node (lf 141303419347153) (lf 87970459942926) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 140753327095916) (lf 6789122479188201341064)) (node (lf 35738222026797) (lf 1144050654123114616) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967038151) (lf 1144046259633373248) (lf 14967038151) (lf 14967038151)) (node (lf 17114816731) (lf 7305703368091958116372) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516209176) (lf 131951597019160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 7231970428395444469768) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 129754989428796) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 7305793455477668479024) (lf 110511187370119)) (node (lf 129754989985965) (lf 95666840535086) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490495625) (lf 7084360458003596869660) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 8707709956493916209164) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136316053) (lf 3293533) (lf 9445732872617296904260) (lf 117110136316053)) (node (lf 134153036562613) (lf 116557561462868) (lf 134153036562613) (lf 134153036562613)) (node (lf 132505178579145) (lf 1144006672785342504) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 8191237152325639897102) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 13087522846) (lf 103914654638221) (lf 103914654638221)) (node (lf 95507501207548606221221916) (lf 102265050841116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 117661972889752) (lf 8190984947447971807240) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852565098911132447113276) (lf 8781532965983954173972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6778429485) (lf 954848892238331932) (lf 6778429485) (lf 6778429485)) (node (lf 106115691323553) (lf 105565599039546) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 8117504215927661133832) (lf 53332690051105) (lf 53332690051105)) (node (lf 1157564759124410608) (lf 122059750096976) (lf 1157564759124410608) (lf 1157564759124410608)))))))
set_option maxRecDepth 524288 in
private def p40032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a444e587df02262ac49078a188c27003c00f874506760d1c08583410c262b2c4e78ac9110f038c4434613801e007c3a2833b068e042c186830b062a0c4404a87df0c26044c50e8a1f241e2c3a309c7df068e0c7c188923d13be279c3aa83590f961f344e686a30d76156c2f789c90e0a27041ae82c10c2607341f6864f115a245e4b48916943b044c0718a1d110e2be250ec7550f9a17bc4438a1c944f007c007810b0952126404a92090b86044c5728aed01c62c6456e8a270fbe06fc2f78b6296331f942d58b1915912bb658587e515952b9655687e51521276e4c084a90932005c007871d0e421c8c4ed8a9715322ab42b88575011a2a5454d85c3139601cc2d58e0893b71c8c007871f0e421c744c084a90932007c00b8ae50ae215d404685c30216487c4ed81fd1605276e0fe89db168e2bb407185ab163301cc6d14b178042005c3e587cd0d761ad42b0921895cb1c7c4c081fd162d191e4c08311063e0d041a38b190c8e15dc2b68ae7159a275455d8b1300e60ed41ae87e50fbe075458d8b1f164604f43aa88510f96204c35d88b113a748dc53e464793022c641a38341063e0c4432389d315fa2b2c2b88ae515fe01cc3f287df03aa2c1c5858b0f027a1d5442883590f96204c55c86bb11620ed41ae8a7b246f0b041f64b1986760d1c1a0831f0622272c5488a990ae22a5454d80730fca1f7c0ea8aa5155a2ac409e8755109a0d643e58819151a1aec44883b514ee214e105830e8c8f0d0418983111302025458c8853159a2aec323820b14fa0ae435b8b1a90a7260491c923d01c6007c007833b068e042c1a080170ae2023491b800f002e0d1c2b8808d13022c6491c923d01c61c6c00f833b02160c7c18988530dfe196492087e5247e1d5435a8b54a483221c574523f8fca1f7c40a875b16c52c6691c801f001e0cec1a3810b1631214e1888359130248e491e80e30e360c7c1898095247e205455e8647165e082c53f86b7057120563ef81d5158a04e41ae885305ea2054446523f86220d644c087cb0d6a1b0c5608a850416191a91ec34706820c444e789dd2477275c90487df13be279c3aa86b50f9548e600f800f06760d1c08583410622083491c864724762aee1888abb06b21d843ad8b230fb22c7a58cc017001e277458c80e30ae202344438aeea47748ec4e692090eb60d6291dc0e3068e0c4400b800f0ae202344438ae9156e1f7c1ac876115f148e61a38341002e003c56689cf0ae2038c04692379592221e0398da68c8f1c6c1a3874106820c7c24c8023001e0ed41ae830f1122206444382f501c607dc0fe89d5138a276c2b8844324121a54323519382720c3c8c9884ca46b087c35b865ca4671c743a25231879e1d5491287cca45f05ac79b522d951629cc1228ac4a457458c40b8920a453007c00b8561035204b2913c7550e09489625484a1012a008c0108017001e17cc08d81e50369488e3968302a4430564046521f964e07f454d521d8aea17ca90dc1b50be54866111831ca42f3cdc90ac16b1c59484e3f28b2ea4232054429520f8bde06fa906c7610e09298e53181f903ee2a7a531ca6303fa294a905cad303f22962904c9d713c61f944e7520780e625d2902c0932407095c12c8e7496bb1f945ae520184be47fe3338680a3fb25a447542b58eaa1f2a159c2b3062e0ad28fdc14f02fa07ca424c93510911eb63d686f90f5131866308cdd06ce338a8fcc75b06ad47de39287ab23eb1bfc31f51f38e4e1eaa8f8d1931159190610d86210cb1108e32086fb0c8d107e2118311083d33a66768ce70fb633a28f7c311062e08fa8f6ce271e3a05d477a51eb8302012c05251e9879e1f328f3c17923c5479607d91e38126012405251e18826100418e51df8abe11728eec9271177252445d51db862e106a8b6c4bf0092061c052487d809645b214fc29f061e21f44a88894a3b310bc22f51d78126012c25d80a696bf2d7c59987df15b1475619e834303e1474e10b865c847b08f418982428237047408d85f3095200aa8e8c0950181473e10f91cd8c3619628e5c03904c6026c8e4c2c7238f20a44ad8880a38b025405f80c10116022409483d7068645ca8e1c4b509b6140a8bec09322f947064ac8872901b026c415880d117610ea8dfc82d237b24d447e51bb884a18cc21d51b9884a18cc020843aa36f19b40fa887984360864365480f901e21e28dac66d095946ce3718506a3630104212843b041246be45f8869921221a28d6c59d0e0946ae26f84e1057121d64ad8874a3530a540594863a30a218a8d3c0b32303460443a51a589c214128bdc03922f6026a8d1c041045e11a48d0c05700f1467e335828f048d46761a1823aa337155c37b88ed2333258449f48c392b2230a8cbc6670cfd46561878887232725a4448519190e62564413518f80ba02ca8c6c4b30daa462e26f8504a31302cc2438246a30f209c8c2c9591065460e0a2831ca303256c41a517f92562424417517d896a029a8bdc20522f320ac433c94910cd45de27080c08a17125c24f85028a131424248850aa2eb16ac389877a9223244c48840f78a1e155a078c0f101ee00aa8b9c217063945c61ea876106a945be27680c4a2db12ec22243f5877207341fa516b8d86197e10f865ea2d3085c32c51678ad204842c3516580da118a1f7c32106ba0fba8b1c6150c9d) (q (ReplayFast.packedGroup 6 0xe5c1cd8a33145a037c12b8e2e83f70d6c1988a99155a07ec54d89d714061c3c06f881185ea2224408894d0e7507ee3b487e713f20e6c4f789c512e6294c0e880df1ea23d640fd81fd0cce1a048ee843c93f32a444e789f9156f037c0e88f36955b0e5c1d08aa394b21f9c52f4a998956008c0108a99072e2a8c56787dd165e2cec382830306221f2c35a84230c492a8e3f389cf13f207447de4a99953e1f9c0fb8a9107122a6254fc1f715352a663ed81f7151a2a9455883cf0f962a5e35d824514ed2a5625484990b92289c1cc8a1d15060e5453e4a83947e1f845244a7d83ee29ee54d87e1155929e6456894c944f287c59b87e3159d287e3f087e715b9287652f87e114e1286608e89e787b606d24eec3671ee106ee1e681b4836f06dc18c81ba93b73eec0b88e3e93a7024c90b8f4293a3076441489cd92b621722acc3db0ab1205e40b88b2939712a424c8093031e06341d185c290a3254442849c987920d422acc0950252483a1a3c3350e5e0d1a186c30d13650d1e1cb82fe861b26042508023002e003c18685550ab2213c1a385770af61c8422e8a95139602343a28a9b00e60c4c1a089d115222a8c3ef865d154a1ad45584347909e15641868555130212a4250809515360d1c38f874506220c541a08a9115ca1f7c5528ab10d1e1d543d187a50f9a21bc90d4347909e2a6c54b85550046007c25485270956008454f83470afa272c08a89c90e8a0c441a08a9115ca1f7c5528ab10eaa1c143e586b50c49272637c871d15ca2ab43eb8aa515620f3c3e587cd0d461ad42e78aa3127b03dc106891da2c62246477888f927624721a3c84f153e008c24c800f08922a6c54b84a90afe2a541a384370e8a1c7455685c30b5643c2429c71f13aa0c4c3a2484f8e460cec3a24819a456223a2acc981061a15643a2871f0e3a00841778a1d10321be42aa801703fa2d1c3eb8b3f16960f3c3e587cd0d6a1aec9128223063a48a453182df0841206650e89cd0fca07f45a3464792c2213a2acc98106460bbc18685550952128404a801f001e0c4418a83410e820d1c4e485770216191c2ac8acb159e273c071811510a62b8444887550f9a173c2f980f7036a23ac0e08819109a04e2448cacb159e12a424c85c315ba16ac7cc48538aaa12a425087af0baa17c47cf45598aaa007c00782ef02160c5418888530ab22bfc0718f46902b206449e86f68ab3045418a831306220c8c2aa81d50fbe22442ac8359102a2c1c58786b513b920560ea81150e36038c09c8815109a1f3440c85cf11d603da2acc1150dfe276c32d850f01c6112c09c855923fa2132448c7df0046007c25485270646274c37f89db0e36038c448920d247d276e5768755161d22463f281d506461c6c0718139102a21343aa8819169e2b0c448820d1431274e2508023002e118c3ef801f0952149c19184ab00420d64382862513a617cc3e68a1e93a71f940388095036a26dc250849913b6274c3d249db8942126443787a313a718e43478507090521be254849910dd214e011801f0952149c25584a109320254010920913ae48ec4ed4647861a1554011801f095227242bb8527068e1d041a083150622260419184ab0942126404a8021002e214c23189d30c8e48244eb89db8fbe277c4f387550e0a1f3431285f30d1e06d43d187a510df060c2e2464786220c8c08a89db15fe191c4378aed0fbe04f4587884d0eaa20641ac8891157228661da830e93b70454287871b01c604ec426884f10322044475888911ca03dc17a853506b60d742fe83511579274e5658acf139e143c38d80e3022a04ec426884f1032204447588e501ee17f429a4853939215dc1a3874106820c4c1888981061a276c42984790cb61bfc1ac89cd064648ec08a8a1913a628743ef8a1f961e1c6c0718814943b07f45934a1983fa2cfa4edc9d50c3611c432148538aaa008c00f84a90a4e003c177810b06222734429923b13b6277432986b50e0a1d549098b5493bb0c4c18887cb0dfe19624edc9dd0fbe276c57f49dd961e276e0718d9490a7192418983110cb61bfc1ac885313ae1f7c4ef89d313cd214e191811503fa2c0c593871b01c620544298b3e939b07f456949c9868e0d04188830d1302005c007808d139204544e680731b79275630d865a90a70c4c188832313a62cac0ea87e5027a2d3c426875510320d643e58891157e1aec1da88531505274e35a865c93a311346fd49cd86462b2457487e50fbe075457a8af115f21d541ac87cb156e1ad435d83b506ba2bbc53c820d05820c3c8f883ec939315542508017004611744e7920913ae27443ef89df13ce1d543e586b513ba11349038dfa915f22bc456c9611111221e3b087cc90df0c541888095038207240da8a1e8c8f08341058b0514f648d4583461390322244187430d93b61d14323830b06760d1c1a0831f0622260418685770ae22bf454c8acd13aa2c4c38d80e315761f943ef81d506ba2c7c58d8b2305ea1d5444487cb10221aec45789d2861b276c3a28647061a0c2c19d834706820c7c1888981002e003c04686130ada2a6456689d516262b9c55d87e50fbe0754039835d163e2c6c59187550f961aec53e82c107da08d4458895110dd184e3a2833b068e007c007810b0c262a6c57f89d7110e2ba2309c745068e15fc19d8341062a0c4404a8a270c26) (ReplayFast.packedGroup 6 0xd860e7814f12e60c3452181e710de0e6c4bc89db029e12a424c856f0b8a0d841f6486f839e07940f3815b12e60c34254849910de2a5c91883cf0eaa282c2b78a890b8a1e9a437c1cf12e60c3443789dba46229da437c1cf03ce25cc0a78a43095212642b785c50f5a0fb443789ae87db28fc51d83ed1465274e0ba8f70938705cc7254973839e0c345138a8d067e0f3c53f8a1d13b6274c18e830d12e62a340e78a27079e2a0c0f28a3109521284010801713852a0e0e78a7f061a28744ed89d3144e25cc54683cf14620cfc25484a1012a008400b81b5063a270e11189c30f9e1f2c2f986ff0abe195a4e9c1470286274a53dc4990046003c2b785730885276e50187e1141d274e4ed89d2943b29fc1868a27039e2a0c04981e703260e541cc8a7b03ee2872544c4a909421be43e68b170be529fe1868a27151a0f3c0e7833f095212642e481e7152a107253ec3cf0f9d29ce3aa87c894b3258447249db8126276c0498a5894b707dc5394a5982c6294e0b38e4a94931c3439d4a43872e0cd439483009473095c71f4a2d95822a141228a6886c30d844c2487192d2252a3d4c33110e10e263b0835883f71c3c39d41cf9346073c0fd830d0fc21f6c1c48a2d0f52272c5448a7307360de2516ca49145a291c1cd89f98d261eb23d4c30d0fc226dc1c481cf03f61d543d48a6907361eb43d386950e522cfc0fe8aa48f530e243aa81fb061a1ccc3d485810e4e0d1c3d387a307362ada3d4c3890eaa073c0fd830d13f21ea439387a7073626124fcc3cf066a2c5a3d4c01f001e042c3d487ad10df1a4c55b47a990de0e6c52d89ef14a60fb607285ad1e850e2618687e70fb6073c0fd8733003e003c5138a5915ae2b8434987550f521e8c1d28aad0e4e04142c089f90ab207b20e7c30d071228dc0e7838b95c21f9c59d41cf861a0e2451381fb0eaa28e451f89d7159e2cbc161833103ee2a6c39487a70f460d6c1c583a30d1e2af45018b27076a073c38583ec916322c44a7c951129d28e61868a2704961f9c56b8a39148607dc5484a438eaa1ca455f87a287130c341c48a8303f6290c53e8a8d070629fa546ca8916761f5459b4a898fc21f6c5b14a7f92e6268c3f08ac3146209145444a31812a0b6451849c38042005c35a86bb044525ce59787e116a90e2618681fb14860e5c1c489c312e629fc0fb8a8c92e725cc3ed8a9e952f280c3ed8a1094ff0f3c3aa87cb14c707dc54b8aa493870c340fd8a43071228fc3ed8a4d079e1d544e14a438496268c3f087db1112298c5248a4d0f5a1d5434787a714861ca40ff8a3294c7092c4d187e10fb622244f589b704961eb43aa868f0f4e1ca453149eb96c61eb434781f916952226255849916b22d543d687550d361c943d342bd848a29fa0fdc30d0952126400f800f03f617142e182bd031205f40858729111227ac19a841d079e29de4d187db137527ae1258a37159228dc51f8b3b0eaa2cbc3d2868f03f22c9a444c4990952170c3948a77146e222452f8b3b0eaa27ac5974a77883e0cd420e83cf1346272e3ed8b5905be29ca15ec30d0e6607ec2c084990952170c2e28093057a21bc0c689cb130a2aec54c49cb946e222459d855903e1222604987e7143e29643cd828490df0e741d28aa2857b0c340fd84990952170c2e28093057a06344e5839d11121f9c54881f71471204e0e58a1a857b0af43ed89a2857b126425485c310de0af44d143ed87da22c4409894f0e750af63f382bd0df21d545268acd15c10af653b879b15722b5c34782bc957329c45668a3315ce291a53bc7a50e521c941b08ae514650d860fb898c857b092c9058a3883f70c3429d85450a82150c0fd836103062a543c687a1057a07ca51bc7db0fba2b3a15ec35b061a0e5c1cd838908160fec15e89ef14a6271406f8811864e1c3c40842bd861a0af43ed8888857b481404a89c3057a07dc5528ab114ee28c635d82b2938728dc5238a4d0f961aec1228a3086c30d8455c8a7111121f843ed89c3149228cc5238a4d0eaa1e94573c68f15cb07fc52149c3938629f2566ca711387092c0fb8a63154a270c5584acb8eaa1e9255cca270b8247e40f68acb159e2ae43ee8b2f16761d541ed87a50dae1f2a565c24b0fb62b263f38ae114722b5c3aa87a5157f1a3c9054ab9947e2b3c55e82c306be3f121b0c361134521c611a873b10e224ec4a94361895212643f087db143e29c41b081610b922ae44c28abb85be26ba55cc3790eaa1e9454c8a2d14d22ade3478a629533024c13e437981262d644ef8a7286c30d841bc4a71866a0c0250fca99143d0de604983790b82282c4f789df8d260a0a1bcc09304fa29c21b0cabf0b8229c416f8b5483f712a424c809303f606342e491f906f20d8455c8a99083e2aec4ef8ab7157f282c16f89ee93bf271416f89de9577294c16f8aa49573024c0c68a9b13ae280c55e80df13b90d868fc8093031a0c0419a8a9913ae280c55e8acf039e0d847d94a998fb61f9c5708a5915ae1d544f5c6930f490de6182837893871d5434787a486f312642548093031a17241bc8889953e28fa1bcc093031a1f6c3f38379138622244fc49c38eaa25ce0fb8ab09113107c3d281f7154a2ac436b83cf0f950de6049818d138627ac51981d106f2037c7a741fb8a52024c54a85c10f1a1e840fd89c3147e27ac3f381d11472))) (q (ReplayFast.packedGroup 6 0x20ce4198959103525ce5418a2716ba2cca4b3c315062206fa46ac8d5091d204e45c88d88f6f00ec39cc09b09ea128641888ab11c10ece1e983508393252440f40df8a52170a010c021136e072406f81c1073a128420f41c98392037c0e08a970766128606f81c10fde293c54443b394ee25f20e4c1c912f2071c4d141c9950a037c01081c1149e26dc1ce87ef083d037e01081c10952128404a897512e606dc2f880df15ba2cdc0e48b630fbe270485940df92e6070404a84a9036e25d425085f1025206d41e983b3062e26742e784ab01be42cc2af899510261a8c36686d10fee27544d489bb132226cc38587510f6e0cb439c887190e2259a409c1c112e62674409898893af20d44e7c95b1249204e04a881281bf1f4c06f499d812a297a4b9c975095212842fb8a88848b22bc17a41c993c62b72010c24512e62b3c010824512e62b3c0e081c90ed212a42508095167626743ec81b7139e42ca4cec2450952128451185f7150909160e481c1048a275c19f8421079e26724ebc1c10392091485987e50fae275c3b484a90942286c541921d1509275e04a811d14ee06d41ed8ae0848b07243b481c10952128404a8245036e04740da87c1079a273e2f889c18aea2002122c97d0392091425484a1150a17cc24c84a1143d204e777838b853a42c20e4c769038212a424c8093001e007c4b981c91522204c4e090b314fe0e2c39087230b86042c54a818f14061f5c50849c18ed212a440989730392070404a81b7094217c41228499100215c4281481392e625d20e4c813159e07244eb4813902627044e7481383aa204a54cc5850afe1fc452dc721061925d6010899492e7070412289750ed22a2452787f5133242cc19e8972949f12a425080950bee17c42b081ba933b070425484a1216629dc2fb8a8514461f5c5144999879e1fd42104975893212842834245838202544d18a5b153226644ba81cb12fa2a441e68419036a0e641c3831b130a26441578245131126665448a9914b6024c0e089a30ed212a424c8a9b0ade15cc53d85c3133a26640c785ab149e4264841846d1ba92a6e25484a1244a0f3c2f84a89838202540db8a8895331da454bc4a9093225e42e48a9494b702540e089a30ed212a425089950fca008452d81d5216620040db89750aea17c254ac0931c8205ac7e64a91812a2a3618a8311036929de04a8a76951725a44b34a8992fa2a167e78095033e3b1a541ca2715b129fe3a2838a94f3298c04d48b992b622e253bc3cd08420c540da4a6994d20262536c5450b8929a621c8a63906222ac4604a5f87ae0abc18d81b492cb231c4a488369167240c4ac88d6823722cc45a8964804307040118021001e005c250809514b606dc2f783db036a046c4d181d512e9296e4be81cd1345293e0078017149b054c044488b92a2222a523c0e305e922764b4889c938307344e041c98392075451149e3966e07544f14a3f862221ba51dc213055e0c4411d4a1d87ae0aba503d09d2126119c84349f3842e196a1a3c3cb068d27be10b89d4938b0c640af49af94f20bd24c6cfbd1c9e05ac805434784260b5415740df81be26ba15ec017001e090e0ac808881bf0af41a38397073a0e6c0e782e1067a28ec347823b04860c5c1098421143a05644f7898d135202540ff89c5149e037c760828d1ecd27be4f989ef03fe281a51dc347039e0b84378823d146f128424c8a338902140a518c55f0be5287e2b98502868f0d1c50f4a2d8a761c1250fc1cf06f226ca50ec01f001e282e0a7810493d70f6435d82130571272e38087a6857b073c15e8889866e156639482fe857b073c15e8379868a48ca1b0c3d90d950af64d981cf13960d8419e8559079e106c16d82bc86c32cbc5a887e715ad0af64e582bd23f2073c1b08769039e12ac25484a109322cbc5a887db0fce15644448ad70eaa171419e83cf0f96106c20e82d503ce1b2c2c38581042e115c4ea436186c20de43f389eb15ae0cf420d83cf0ab10de61bc8aa893d727ac5608ad714d20b541228a8486c30d8454d49eb8fce2cba4e5c9cb039e276c1a389b293b70cf41e782e10835272e0e7838b067a272a1c5c38b16bd272e170841b10df0c5c11d4559965e1f6c5ac4379968607fc53642bd8e4e073c15e89b3061b0d143a242bd8e4e0c340e782bd0f4e1eb43aa8378857b073c393830d067a47e404985590eaa1e244378abd165e0b8420d828307960af452f486f867a024c3ed8b5905c2106c14183cb24591566393830d23f2073c3d2886f06f30de454d87db15610de62ac87db16b20b84347837903fe2d2a437c1cf067a0f3c3e5841b05aa1b5c16d8a2c861b0c3454d87e715210c361c587550f4a0c342accb2f0d1e1a4c1b0cb2703fe297a186c7e7143e2b5c34781ff15a5073e18681cf068f21bc4d141cf861a268c3ed836112e6073c19f8347148e2d641e7875507121f2c20e8ac107360e5c5318a68868f0c344d187db06c225cc3b481cf095212642ac8a4d13b6290c1a3839701f2107c2e289eb1395276e3ed8a4d13b62ac41cd8a5a8e771c3407b873b11d721c44754559867e0f3c2ac839d0839156619f84a9093248c41e787550ade15643e584211512171436b87a293b747e43ed833f083e10741e783cb158a272c1228a8a86c3268c186836110df1f9c4ca43ed823203da1c5ca370715) (q (ReplayFast.packedGroup 6 0x25e27e2c289048d2d7e0858194818702540d680c30962165c5af85070bee443c1ec8fc4a41f017c905c045010d48263df82ad0d990d561e983549c7f38fc0b4816d1c9538fe7dd81751c7d481637f86750cb61b428f8c4b50a0d47b660a8c0b0fb630428b7c27f22f9443e06186bb0bed433e30585b6a09f15142e1504d87ca0b227e2c7ed05693ede0ac81f09f4705e40a781ea9237254448d4f378a361c12789c743100124fe49f86f69deb04741eb81b49dc705a47244e819fee131c8004821926a20825afc4b10b2e2d7c2e1492595ba2362422c92512b6236229fc4b70a7d207e4ad884480fb220c4a4881f00f701f4000807a8a7f10b42e1854d0a7e2d52423c949108d36564a7890e9a63256445b4d2f84260ac25b1c56b0be52d7e2cb81ad0be615ac5954b5d8b2e17225acc05f0086022a430c8ab10c12d562568b518cea19cc3824b4f835a2aa25a5c77322292d1e04a80c296870f940ed4b3f8ada2002599c42d008e11fc2224b2f91ca443c26a910a91cb132c264911e8c8f191c4724acb8b2e2b3456585f6965712c42814b278db22c7e3de86cc96371c743d54b198eb60d4a58bc4330e092c3e02180a4914b256c4524b07867e1062582c5fd0b6d2c0e54881f095fb47044914af98296022257ac05f23a12bc6232850295df09a41338e94906322ac4184aed825e01da574c5410b892b9e49a885e95cb22041644ae190e6256443f4add92b623e256cc225010d2b5e48d895112d92b4e04a8ac1001a02fa567d1bd0b6d2b362cb8aa895931c9c3d24ac381262b0a562c0951585130e01784c29587017c05f4ac1897e0254552c181014929a6017809a943711b41178a0389f60b34278c88511bd130e2438a76869f29a41a78a03098613c426584cd092a124c2488ac114362a92560ca69069e130c035849309222b02534c34f096e280c2649140869f130c26484cd069e183453490f89577060c0f94a699f6a1254248855f0be606b4780434f869e3fc2501c4c3069e132427884cb099a168c3038609140629a452f4a03957601ac5018493092241bc560c47123bd280e8ab84950922280a55dc4950926124479a8f2b1437157c23885f108b61ad460d44c3869e131c2618607224d130e261834f1436131c26484f10996125424c84911576437c86d90e121c6436430684bf20823a040d685f70be61f1c2b080bf00a2017c0348de7063a056c560907f082207c2560c02f04d62afe04d882912b6207455ec22f00f12846017807889870d3c26384cd1df63c4c25b86071e110d3e1a784c31422131c26584cd1576182424a84911d9a2af42fb87bd1ff52af60d68fb6957712dc26391129423130c2638fe28987130c5084ab98db61b32508c34f099612542488a11096e12fc74587bd0abe17c2508c34f0abe0d3c26584cd092a124c24885f30be21ef450884bb1c5611c4035845c9423132c2668a1095531ef42fb44c3869e286c26584cd09862aa255bc04701192ac63c387930e092ab6032847323b12aa624a84930922157c2f887bd154a01ac8ef847122052a9678184b71e41130e04b84cb099a13bc24a84930922168c30484c30abe11c42f8845b08ba1ef43e0822100d601b4771831d02b62a8e3a18584950b087c1584a779512026a1a7ca1b098e132427884cb099a121c24284ef14ee2a141a7911b00d63c9254fc14f15071524083434f869e446a53fc77704e605d4340845fa2fe02721a7c4b70976124c248847108ba117c2ae8563069e14a42b685490a8e2a0c32986550e0a1ee45488801100a1da43c38a7f0db63bd48f68f271e3a3bb413485b9152f1a0454ac92b11fd29fe2488a7e9523100c20a831c951345fc3404a838926124422f8ead1e5245148ac8fa3006e05c404c8831115624042dc87690eee433c2078801100e2a0c375865923a21bfc15287d095071264248821f01810d3e8aa8493092211c422e85630aba117c25b84bb0ca6195424b849909222a2454887430e7e2a0c18e87051e4e3c747138403069e1b3440182a70f0e3bb4141826b1a5d0d3e7138f27092e125436d87f71dda1d9c135834f1dea0a0c3bb8d309523161c0ad831d0806201435b8f25133a45ba544c7b90f7e1c1418e873f02b6161a542c4c7099213c426584cd09261244542860920a241b476e847100d629fc22f4a83892e12642488743063a1efc156916f15061b32542c4b722812a0e24b84950fee1d0c39f831d0e0a0f4c3b34a7fa3a21adc60d4a77899243e2513c7690d01287e40386bb1001286e26484b921f229dc51384b909e2286c50f86d3183529de25e84b9098e132426684950922297c53490f71dfa43643068a03208929a626384cd092a124430386091e0a438c501904e94bf43fc30390ee944f12e42648a2721f1293e3a18580910b24244424a27897a12e426384cd092e12542488a1b143e1b4c3de85f70d8e115c77d90d9035a18248204a1f898e132c2af90e0943712f425c84cb099a125424885f30be21ef4508d0f51e0618240d6904c9407157c4f1c1ad0be52706470890109ea12142da49bb807629a24dbc04d096e153c22149b3806e058c04c499d834e06ac18e4995841a458a495c909125517e625d80aa8beb17e424e85f48d73127c25385f28d671ae435984ac910f0f54443499181f2262619c830092f31b64283497580ee) (ReplayFast.packedGroup 6 0x25948c74109821e0044084532594d248b4508532382b607ca345c4b90c7218ec21f8ee30b961a2c2565321897a1a5c914c79b0f123b8c9148704a63f0f4458c531da45a026298dc26323464c669168a68a62f05c429889baa5b74b6c5344a9f809a2a7a98ac827230a4bca989c4ed15854c46216930f888a110c25686390c7614742cf8704a61b0d1411d52cd808e4b32985c47f01114c265668086a60f1e3c3825305897a4c0e3ca8696a603011c0ac92cca5ff14c421c52fd84f2475a97dc5bf0b2e166c3e88802a5f306641ef81f0a5ef1da434b52f5904e027a3b0c807100a1d543e843d587aa1d843e852f3851a463a978c4d9053a443a977c491093e1a6a976d191048d4bae05f806706394ba62a48448a5cf19b436b869aa53b136494e52e58c4e1a6a971c159010d4b86338866f25bf14f42a38704a307162c2da415782ae460a96ec83101314b6e01d846923324b660fc843aa5af011c2a492b4a5ab1c9c3d352d388ca4762968c6330d064b3e57e82468a3f147c06952cd88e6019404452cb901e091a964c627258f11c443e52c58f7a17c2093c123024e00aa961d18501614b0605b92bfa302091a931c04b097e498a95ec72b0aa54aee00c8088a5731d7c38252b78e5618fa95ac47f088524ee253893aa5671dbc34052b18ade1172957c55f08b54ab614692ad106a02ca956c8752557199c1468246a55349b421d52a789da2b4a952c159011d4a869508246a54723dc2da52a190f6235294fc4bb0096029294ec05323514a6e20b81f0a53324bc48c5297853a091a22ac55508a94a56273806b05120312949c4170db60baa948c171006e027a947c04d08914a36340928b891a16da944c1a111354a1e298843ca50b1c7c30d863ea5071ef44014145828a2b32940c9370d5549fe023806508e6022a93ec84312d9495e1ff9256a4f700bc04c520b8296482a92ac4b7009a153c224524785524742904c0530161477e1358a68a38b139422e51b7855213b45a3510f80a602ca08dc11b0ef52d8e273806b01892d3e14a918e965f198c14a86ac964f165c27485f6959b08dc565c23906392aa6273806b017d25e60298827230a02ca4b8c49d236d25a6276910e92c313ac5b1495f89d22b2a4adc05f2389203601d880c92b3131c9234951898e02424a4c42524a9251e26f8978928b13a45a7494389da48224a0c4e912f124fe2748b26927713a4554491389c6477a21cc425087110f6212843c8877109421d4455884e1152229c42708a51146213845087df0ed41f748e5965e233e26388e4916b13a45664841916a2102451c8b51145215645a885491572544467484392a2210a454c8ab115121ee455887a90d722ac435484b9156212a41ec8ab107922664ad88988017256c005486592b621922cac9130b2923c648988f091cf244c47348579226215a48ac93b122924be4b0893e90172584405490992c2257a44fc961113d03364b480cc90b325a442c4903921225c2453c909114d231e4a488c6912b256444a480992b2202247ac959125d234e4ac89028def251c37b48d1928a1bda467c9410ded23364a186f68b2b23d42ca448f91a2123a44cc8cf091d225e469848e912b2334247430f91320c3a449c897061d210e44a830e907f224c18740cd907e0332420c8430199202e42080cc8017202c00548099012002a93cc095036d463e269918ea4ef011c22245f9812617e24edc7f513b5118e217846288b710bc22d40bd812a02f2062c0950189459621791648a4f10c429340a9812602a2055c0930155028e04980a2888710b42214461885e118222ec42f08b918962198624888310b42204449885a1122223c42d088d11162168444817f025405f5177812a45da053c093014d029604980a4818313b406049b7885a26da93ac4e1158949ce3fb8378839f1f4c0e7516d812645b243ec42d10f924d629485c4920f24d4483527180ca052c022926f88f20222936c8b9103949ae27284ac9dc7166c7715269885e11c44db4ae9896e2ba2518c4e3146149760a5920f047208dc4ce925d03d1499e248849d0b894996150831c926f242449b5263885a150422452618f621ab292fc4ed05521b2a92ec99d012a0ffc16a831d00ce02f292dc15903e5496602384b7085a150423f8442a4af10449285255807609c4319880ca4a7207441a8077016204bc0cc81eaa4a30184031831c954b024c25f8aa4a49f198c356524d8ed2189c342524ba3ba19fa587c093097e0604587524988ce00ec92184f6a48f00bc923482591562092923d243012147ae25b809323d549162aa812f0afd490e46c88290131024623584f6811f023c0068090a48312c4283523f8eee16da8ccc05714210aae18786f72332224a060c09500d20aac060523d8e4a1eaa91dc337020948e628e85a09dc716643824b2f965e133c268913896373b8c7dc489b861e22d444d485f90062c6c40248219042217a91bc94f0e6927360ef88f9939a23e2918c42d095e110a721ce431f6605ac7ed522d903a20a64ad8828a4570fac3b78c12a45310c425650bd87d6435285bd0b70ede42f256dcad115c61f6c56d48fd91fa24d445e52258b2e171290fc33d03e5487672681752011486e3af87cca4331ddc3405217a38e0b32909cd0119fa1f6c6824d319f4e14c488048739a6221ca5a7cb4f092a)))) (q (q (ReplayFast.packedGroup 6 0x52fc46c525b882e496aa61c56d08b9530641588bb087214a42e345cd80ba114a2e3c5c7092a1732a5fc829288152f61eb82b0a97712d4052548990524614a448098a97312d428254b780765052a5ac0890116084c8ce54b38112022c1099310a963010c9d254af89c2140aa56c7b10bc952ae0c58275015152a61a1823e95132a2404f54a788160ba20d4c1af03522b32a52c05d08a1528e02384732769528626a866b24c1527e3bb85b8a93b23f42dc549b91522402a4cc40f03e5525e0d781f0829b053420881f2a92b10e4a49c8fd0b694c260a5804507fe102c208933b24a2033c98454918982478aa47c4a109f152362339400a9170bdc0825489800202c2a43c6670491521601b81710131520e02b8450a903204c21c547f80760262a3ec0890116047456653a589824e92a3dc4ed15e91a8638587348d331a6424b86a0a8f31adca3bc21f0cb151d603987a8a8e7084c11d54718056086418e47598eae1d64256546f8c8618fc9b9c04d08e24dca3d9c3c50f6551b6156946b83562d1aa34c46709e9519e21684b70959519625f81810b89518e38985b10ef5518603584e723a1291e389832b06ea291aa2fd07120ea1dbc830545d8fda0f6435d82b4a8b71f641f8c3bb07e151661dc83f0a8af1acc3e55455895e49da4c8c3a31321514e1dc88b18fc60cb439b88b107e15146243944f91b613daa26c4cd09ee5014059544b8cda1a72a24c7550f992c162c58b04a88f165c27484aca88b3b8c3c485c2a88700e4a20c271013550fe0008098a87b17ec279543ba7ea2542a1cc3db0fa150de30384f2a86b149c99e54338cc21da434e54318a4e4cfaa17c5c50b9a16243b4889512461a02a16c49f0d731ae42f883db0f9550ae94c89948a5f015c2c5852ea853015c98e8035084a207446288d900ee114427a81310c06074404c89bb105623b445d87170875509e0d681f0a84b129c34d5423894e1712a10c06723c1507e0248187015550760b085b6a6b300c49ac541b8a76150c99f5419a82e1284a005417805e50560b58098a8274ffc27a541183024d420a3c15b028e0c72962c4e92589503e961881aa67b1a8434d87572679503627581ad017d502e20b82eca81324ac33f5407a586235aa02c83d11c1500e46b91852411500630484f490d721ac49653ff904a23829fec00b1017202c41f53fb84ae45ea9fcc057263b00bc98e53f78f2a170a779c4cd1de54fd646388daa65319b436b82a909da0304994869aa7e724ac85fc8df09ed41e68bf809aa073128404d4ef3898e13242659039218a41e477990bf27e306b48db53ef806e026a9f6c2c7016a4fae8c2887ea377135c0cf80b496ab10bc5aa4873808221cc8dd53e9a30a02d29f3d1850b1d4f9600c808ca7c719b436653e1907a2352940c72d05fd225e9408896a35f46bc21d53d588d200d49ea53df8ed21a7a9eec62710f94f6e0a9920ea35f46bc102429f877a0a7a9ecc22505cd4cb6268932ca7af49940d8c1b1017d4f568d1863325514f4e0038074a7a3186c38253cf8b3e16749d053cd8cce094c33f892b112d4f2e41288d4a7930104319843ca337199c44a458f80ba134c058452f8b1e163401a846908a201dc08a843908761144229852f0c2a466a9e3c597030e29b29e2c66711314e4e2a49392a7872b0c1eb8af4a78313ac0d98ac2a77f178c2aa845c96ab13945aa53bd852a02d29ddc66704a6091a9dcc667048d4ede23c93b589ce01948ec895b08b94ece032842f08f2244a8d4c4d923514ec63b7860b0b754ebe1938736a75b0a748c753ab86360ac29d4c5970abe4ea4256861f08c54ea62af865908c5212645e88c1109220949d3c0e9000e01da35ec5970abe118c35e85f0a4db014c01f935924da4bfe01f92fea74b09e40534821904207629d1c29d25814db60cf85ff26d94e8631c863b0e094e7e56e9182a73b20d44e7935ea737460c9b2883d12014e6694b9181231d4e5e355893710754e562a0939388e2110a9c8c21b0c4207d29c7c63326bd4e3602f9265159a0544907531182ba052418e52e1a5c24c429c5c7250c7d4e2626a8894a4cb02fc93291d0a70f06c40d9831ca4cb0f5c93251838bfe460a9c2c5970b854e0e40e882924f5228e1a688a30ded4e0618881b8a63b058c98e9358a6ff19ac123537d80ce01a418e537b91ce23429bcd33f095923b628785570a6a2964476537789724b5a9bac04d26e712e42a48442a6e3226c479855701ee16342da414382aa050c18e536fa30202d29a9c42f26a54db69b2936b83b24da65738838a6cf01bc18e536589ae067c0585363808a15140a98106a6c302c48c38098a6bf198c33f4551897a1e6c2a885ca81a30344382535d80a601da9add34301314d66099807692cb114c4b280b0a6af17f42d95189851a46229aac04301494d4e336926aa6a3130413c80a8a69f298c943534d84c6026a9a5d341231d4d26082872f020d4d1e0d684eb1589491e2769246a68b026c9a1ca6308754d0641a882901354cfe338933d8cde1c1299dc105020e1cbc17f53398e5a0c1299bc4530512192436553358ed216ca999c257252f19ac94b533184a229a2997cee30e0a19c4256532d8cd62262995c42d097212b2994c9d50d952a0e0268a82a6334a74419807481a30344293519984c608bc98c9198a64f1274574410f88a6) (q (ReplayFast.packedGroup 6 0x1c411f5639a3fa2572b1bc129037d58d62bd8104ac6746449dc56318e2a0bd2b17c3350ab158b607c818c913b22741a6562b84b2399277ac0951de958a63a7834cac4f0f643e756258fb2588e3a487b487a30f441ac5621899a535ea6b927aac3f24244a6536f89b24dbc94b55cb89b2572a8bcd179041122c638488b0ac3b2ac4400561b87b25122b0cc7990b911d463a887b4a70700bc029938300f1585e19b9222ac2b189c9ad56138ea217643da533786760c0293cc33b0e460bfa59bc4d3266d2bfe36e924094e31cbc0818a70942b49e450a49ff93fe2cdc2d88afeac232114340560f84b219ac14e92d096171e8434e4a0f84be027a4ffc9ff0b5a16bc58549ff93fe16ac5074a218baa176451049a3934e268c015560d88ea1422a59c3d72965471e16491c7013d582e2a2857e949b011452656098f8206bc2fb490b9216178ab03c343063958161cc841eac0702d49f582c8ac0305ac04e55a38086568aaffc2c706520b22afec24b252d57ee130904cabf300e49a655f78f3e1c12afac59709ba17daaf9c6072b3557c62b18655063957b694e82952bd957beace95eda7d60b1aaf5c70516a210cca2355e9851a0b1aaf3c4b523cd579630484f8abc701a415855e1a7fe13eaaddc05708d656eaaefc4e700d62aa422e81990aaa178aaddd5bb12a1576e27595daabbb1fec0f955db835a2b4aaecc33905f9566603588df2b3224dc24686a8a55f138c95755cbab9602caaebc55f2a8d57562aa8462924b24942db55d385525182ae8c059033602c2ae7c153011d503ea078076ab9b066409781ecab9720ec49b86acab93006c32091d8ab8f1f7c35655c58d5624e643d8938ab87136c23b95c180ca4762485c90b107a02c2adfc2f317f956f6266805309ee56ee9ff8078ab7313dc9ff8a10ab6f00348be55b580be45daad9c04322f956c68c292f0ab5f017c11c8237133a02f2ad6c2952393472404e55ab84a23a2255dc40b157556a64078248ab4f05fc13a80a2ab4b0cdc17e55a382fe028aad0c16d1685567e0bd840f0761567614680b2ab37523ca42559989ce237c46b893711a617942f081990aaa031423182890c921abaacbc5fb2b2b132427c434f89ee0d3c27d4975853a25d2ac9c4cb099243f2a14c4c72851509624a9424ab23011c223558f89964bfc4099436877f0efc44d558d841a1854328558b833a4822ac4c4ed00d6194c8ec5577899613e2922c4d32aed114641581c9104e230c02b84d100ee491422855878cda12f4a23921b09594cde02e918511864cdc0595585898209ec054555d89b6557295ac04309764ad291fc16d0bfe162c91f558382d2027aac0c2530cce13e4abfc8450cfd55f601a846d087155ee57a93c3296555e601d8438a5331854332929922c54efe2c588d3230a17fc9b2819f00a24efaabbc8c3230a0174a5280b10aaa533aabac05303f22842ab9c4b10a0155c615282a1028e26740f8556f897a129c34385caaadb136c23a8502aad7015c22955698ed219f2ab3c26b013524d60b08934aacb02fc0f8806700d22a42ab1c8bf125619f2ab0c6fb0aa5557e8ca8a46aabb12d423b8502a5bb16dc96e8900aab712cc36f8500aab306b45544913885e11c4489555780d655562178912a7ef165c9fb54c9a9920272aa9c5970a710a7e14f82488a7312f49fb413f8b561c4c29c4137827e0c2409b5551896a4d529b3c06d26cd553e25d8442aa9b136c26e8568aa9744ecaa4c4672245551e2cb84e30be155162368053099a209c4159185039202cc05880792a26044c1e1820b065e464a224c04b0891550e02984cd2827504c03b5541890254fe0a98586aa7b015c23480768a6b143c29a553b91ba13d2935c42f24d554e69ff807aaa6f01ac273845caa6b11b470c5533867e1072a98c471088154be23684f4aa5b1374281552b899613da4e2c33f138a1072a94c4b708910d7e1af8bf0aa4f134ca525525899a13d2a91c16f0131548625b844097072e0c5c284371715547e27080beaa3b12fc0c080a8aa37062408455198e1a1cdaa84c3db0f9d41f678086331e5939fe25f818b0155210e19981131085346e68d8e75aa1239fa68dcd1b1a43097c7334d1ba0fa39d268acd1b1a6a1c5468a4d1b8e361c4c68d4d1d83060eb2688c2551a1f343c6958d1b06ba3482687cd0f1a3a0da46884d0f86c60dd468755178bae23b2954c0352552544aa7dc0ff29f554563c8863eaa2711b401a8076aa2300ec04d550f899a02ca4bac4cd00a625d4059550d8306542e3cc85c6aa1309ac83e55078c663a1aa82c82911b213daa81c6d3289554061178da6a6b700ec9ad54ff824a00aaa7ec65308c553ee39783029ccf09bc733507d84c609b483e4e7f84ca098473f54f9824600aaa7bc6331d6153d602980aea9e7175407b54f1899a02d2a77c05d09a602daa76c4cd09ed53ae27b803f290153a625384950da61a5a9d7c70f275d539e01d8a790871539626384f6a9c700cca70c05300f12036212880ca17f0b247408885217d537e16493eb231d5376008800d0259115e2b484570b0d536e26f86d90a01536633184cb1129535e02992c3104d535627d867f08ca189c2234ab98f7a2ae2a69c1990aaa179aa68c26b0d01533e0cc85f2a99b010c04454cb82e25214a64d1bf0b69531ea468467298b236445c92fea97f) (ReplayFast.packedGroup 6 0x5d2e4358682ae93077c47c85baae8f0a3c35648a9915224b2967c2650cce4b3aba2c3eb0c0a076aba1d65d11ee48fa951c58b0bfe059c29892a2ae83536446b52cfa59e5cf257ec28f04a62bf254bc92b0d05227e91f8777152d20fe4e78880869b0d3444f883eae7f059c298918295fb4dfc57e8156ae7b18cc132867ea97b2aa4a5e9460ae770a3c355495b92b6139c27584ed20021bac23396fb223655ee3018c2e92b7256cabd557f879a1062abdc4652afe3a6cabd9739a21a11a4701557f88ca11b42338dfb1d2655ee02f80432af5256e232806b08ba4764abf8e9b12b608f421a84232276427470197378c6608bc5de557f80d61194236957f1c32373c6ec96f70c665cdaabfc06b23b211744ad8e631d6253dc9d982592afd5cde26495818c065602abfc6671d5255fcaca5735ae6617143cf8ee2ae6717242e385431dc55cc60b481daae5f0fa40ed572d82d205bc7a9572b893a12442e4522fa45e058c0b88fbaa45f48bc7a157298bd6118ab93c16902c63ceab92c16902ea4162b91d1bf013d06c603381b0ae434dfc89a571f885e120c4cd571d88160ec2b8dc495094e1a72b8cc31b24cb01a49325717854a2d1ab8ac06b1552069c932556f8c0e456a81dc4bd0d3255bc34f4f4fa07605d40b88f4ea07740ec0b78f54a92714c4a4992feae2311e4b885025a02e18048125713813e298c21c571182b25c32b87c2a5035602f2b86c083011d5c2e2c58dbaae13132c2649144ae0f17ec3038e16ae0b119c88957038296483ab80c2770f421a62b3ed67d25fd5bfe01d96fda07213daa7cc4bd0f424ed6b6f96f8a0df17ec303906ea71b41840b88f568283020ca3082a509ce05049c64083a8c20a9455484e700be08e49da808323b211740949172a76b08e4a3082a505422aa4273842f2966017c9da96c708c61904a7c56fb88ce414ab7cc27716154cbe25e932eadef555470856f59c0e555c6fb56f382d6460ab78c4bd0d2e129c2e156b989225ae2b77c4d129055bb612d8de2add75aacb2953898b1619ac9c453d789d6017c9eb56e98c0618348a356e788ce13dab72c46729c95b8e23294aeadc3017c57c56df894e1722acac6032b29204e21c881309f55b7601d934cadb71254253869eadb31194aaa56d789424d32b6ac8d92b2d5b4e43d88e0ada3523c04c56cf8aba1c12b66c4eb035a2d1ab65c491093e1a7ab64c6f90dfe190a975c99d25d55b1e094831cad8b12f43d0818316b9498626a9260a9f3017c04a8acd010653e20a0c141241d5b0627096c0ad875aaca7256c189025a12b5fc4a12bc95a3602091ae92b7010c4ad52d184b24b424b4c09512d146261269188875b29cc1d6548d898e5232954c46d2551514e3849452a86f132ca1b46bd89c61af2a52c4d3294927fe0b089feaa4700fca915583805e560a98bc425262d4a1e01f9286ac4b1304b4646cf879a1b3a3a8c3bb2c49173626985cc87830f043a8555b89ba556aa7ec4e529f952ae25f94aaad7b12d405441fb864e07eaa36c4ed28d94f1e25f93c6a72701349c9524ba49610eaa0fc4bf283d29c61ca8a70ac5f0e5cb17554f8096553a224c4bb089153ee19c94fa93231ca44c856bb8e3e0c32b5cc49f0d395ade3358248ad6b1ec4b59cc45182a1f8c62356b1ad5613da585c4bd16155abe20582ecad5b202440d8078ad57204c21d536f853a067c9b756a989ba46ca2f3c7b10bcd5a9e1f582c8856f0f2c15b56a58b16178aa56c5fd29595a8e0aa948a86c30d8436356a189b611dc595569f8c3645a2b4ec15915754d3e01d934f290955e630384f8926b55e449a947ead3710944dd56998a624f22b4bc6090b6917e602585f8ad2b11cc93b545588fa5152b49c59b2741544e02b9512ad235314a00568f898e11acab5538f896252ba0abc265271d05160ab8089028a022a0abc06300c2055c566808ead1b09ec053568b8bfe5a262c594caad0f12c4ab6568589661b8c2824af9808a2be2b41c6dd0a115a0693a94bd2b69115632484550be559fe14a91caacfb298c948567ba6220232b3cd5e509425802121c05f048559de26d845caceb09fc8eb567380c255342c2567191b259be43a828d2775219e4338876a36712cc8d9566da45a01ea929c05324a559ae079802aa87b1324a1e56538992594a9d3c05326c9470e2c585b692bb20544ae877a962f10c458b49c188ea470a425c60908da00d4298813302ce2704412884b274d59a6abf8950accf00ccb32c22f2b75598e23d887c91070a3c10282c710ce220ab30c06b12254f6614493d8acbf1b748c5565d884e162c2678894a5d30134974553b8b6a13248de953aa5c34b84221565b89ae4efab2cc04708e6110a9cac4b72729500e26694032801513e45d944eacaf08bc12680530066462403c5655845e56f2b29c60309e9529623494a4aca3012c2a0954e9217067c26b85ff0b16242ab27c4752c9b157c2bf564b899a5002b24c4d70161462640d9185103a21d48c4564789ba141ab22c58b271152ce02f9246a63f017c93a94b32b691b3e0f29532871f0e3c98f46c98d9e127c36440ab898202aa362c643097218fa1d6c7cf110e0f3c1d646c18d821b1425656438e9e1dea38cc71905e9390e71f8e42ac83175c1f649898e5e03fc4c4563f8e160cc439b563d86665462b09c3c12c2548de91b8962ac77))) (q (ReplayFast.packedGroup 6 0x15142e354e5829e05f42e381ed2c5e0422a6ec76f1511036606c8076a9b320bc361c9372e7519a636190008b2719a42c98894918b087c32e45618ac25372361cfd1118a5e8c233846d08ca00ec21294e52e9e5f7403584e723b2555432495352ace20bc4138829126e23643618e1b1c22132c33194d92fb255da361c4e708ca01ac22e85632aaa47647088655099213e43008e1d1522518436186b72f9a2012a9ac46508ce5d3ca9a57dd918a5e8c236846508ce53946fd974f82b2023c112974f28c25f5614491caae9f089402f803b224609acab3882f12562214163828923a213b40ab9124a9cb2314bd1803b29ca559c41488d92faa5d3cbee57df89965d9abeed7d52f465f6e233846d1bf55f56bea8fbcafb3174435457d5918a00eca72956710522364aca97d52766404abebc1530a8a161abead7a32fa7119c7fb54e5af46119c23688c500763864128809b1052236489193b322a656548385039a0725392be6c55d0ac6139c03585710e861cfc8ec8b510caa250c18e57c98306171ab0ec40f2c395f1619a831cadaf00ecb6b84f6af472314bccc94920355e562649158aee301ac27391d9297b518410f94bca5a3171c29493c8950b0bdc08448c5918a40024adc4eb035a0312462c95b1c9e2314232846d150a4b440218dd8a5a3090c6ec4a85a5a2119c23684652ee200340218a851b695dc6968846708da11941218db500d62a162738aa928c247640d58a84aecf198c35552d188da119c96884ed08ca5f241218ac12ece3824b858e110992090c5608e090bf61094bb88db4952b2a543425771af76577abb3c2432f994b462328e1915db010c12148c592b6393cbb88aed2ece23140068049281a3f3c26492d10bf613cc46c88b925fe3ce2968c6671f9a00d496848c5aece2bb4bd188c49de705e405148c5aece2bb47798fd509963f3c27581ad2ab25034b66806905620f642fa85f70aaa1624be888c52dde424abb3d45115db2bb485755d584fe54727c4c40f0af207ca576caed1de60034a0691531f122bb4006940d22a6132427b88d9117255f429488db039254740c0827f0b8e0e6c0f9812f2f292bb67798ac115da3e2626484f711ae234c80685fb2baa01ac7c455d5899213dc46b842527125e648944f8989ce2aa4a3094bd0332087caea96a495db3bcc01a9015035a5564a0696cd2ece014403482b109ee0f2c46d81f103922bb2779c4ed1f123bcc00691d12f7f0a2443952d1aa3a092cbbb50c38cce492a779cf8921865e8c77990a8a12f46e4319826f2f893bce0d684ed28da030456097bf00ce5b347e6828900d607043338147160607ac0bf827f014e12542f98555212e3bcc3bb92d0a12f5f4c46288d9290613cc3039096afa721d4bad57bfa81a42a4bd1d7a309925f4abd1cac121455dae2c493c4a18751447c450bf89925e8a7c4cf89001a0124a068435217e4054a1e88d9117234c4abe50bfaf7e45227c4cfd309da00d4bcc97d5217e454c2fd943d10265dac46f88db0a5222140e48f8923a20a24117824d058d3e2600c805100d601dc7c4812f02f2041a85fc0c128da13b40d695592d9a0a24975814703e20f7c20390bf049e430abeacac122915e6601a9664aee35e646d8895b1c9e5e64bb890aeaf9f108c61b5771a68e010c587824308f25dc4be790a32fa717ec2c597d111b213cabe8c42527895f3e9a38fceaf9b55646da57cb818251b4276833525d55f2600691d105124b3abdfc0c128da13b497581472f7d5f1e13487770d095f163bb977caf47162cbd1943caf870a3cbe0c66b25415efea8e818103e6101c13f57bd913224c2bddd3c512095ede03597b6927b015c49e57b98392468abdbc55f035a17d423186c3018924f601a893d00f1247e29a891f132924f6a4184532a26045449e57b58fde0ad2bd9c98906021ca42e357b1880e07cabd7c55902115eb61e582b092b7256c80057ab8876477434157a98cc659124e6c5ff247e05b44e657a7a33e2b84bc257a5884a230c2978894af3f198c2688894aeb3198c2688898ad1b18cc132822f2d1923c647883ec909300d409992ff0a62059c424495b92b65e7a468c6630c665d622cac59511a15e8e9e288d8af430a2436455eb8f0a1e44af5579faf323f42bcec4ad0ec71d8c1ab579b8caa118abccd45120355e1e2c593c481bb03741004a27a83e5e1c1258a26af2f0bcc1005795845e01ea35ec42f0d795e4e33382530d015e46b9d864923b15e3e2ad92c4af1b01ac2af8462af17143c9bdd37b0a695e263318680a51b09a43bb816d25195e1e25f81870b955e161479783849e0b2235ec6bd288d036606c880892a7223c4a95781a6b238ea48fc8e7123d5dfe46d9652aee7198cbb9487390e65d6a9d5c31927555df645f892b0d095dee319968caef30f341cc8418aeef18cc92557758c665d5abb9c0410c6609949255771898e1324848576f8c124282bb6c60922815dae01f853110255da627b88d9117246e2bb3c4cb098e44a2bb2c18501455d8e301915282a3054417b951aaec3047418e504d84d24132bafc1890b895d7602193b6aeb7199c12c8246aeb309649255451a372010431982651176514492557578cc6492ab9dc66b2e755d56164929583324a52156c1b3055a2d8aba9c92b2ea3094c8cb574f80d611b423296f72b2a373aba6c4671d25) (q (ReplayFast.packedGroup 6 0x61a49ec825b2b63618486353d980764f6404c94f990522364a7653d9875a61a4c388e0e875b00ec37186d730b61b8c707824b075a6194a7688d91052548c7ee43ad8dc21b5c37184bd0f42060c2058b5d2e3a5b7c89b83ad109e44f4b5a913e9c1f0c3cc348f7104b6144c7d48aff109a3e42187c03b0dc63e44a7a94ed04962364414809902c25b7cc3740af819a5e6476a830f015e4d146de40af819a5e6476a830f015e383c9ec8dcf02c64d6c31397012dd94f660299707263a05849c1c16f29f240f2187c0af1c1e00ec6d38f5727063e449ec809b29ce5fec413882b230a230c0e4830f113a3e1a9ecc24b30de12f401d87a12e02512c3138fa9087656c445b5383a7065512707c03b0dc6383c9ec8e0320ba058cb8353d9807653d4a7688d911b620a445c81c9136610ecaba8dce9c1f369c7ab98311f2102bec3690010dc65aa457f9241093e5be405793d904964d1470753d9898a00ec977862708764d6c9ec816f1bc502be6d38f9f1f5202bc1ff84170f9e3eac3d88c40b0e305bc7ee586f84b63dc2c36c03b29ea53b412588d92ffe20a404c952302c25b7c7ee57ffaffe369ab3bc06508ee59dac35c43b087240ee3138529207561a60c1840b04ee1e841d897012c2e5abac33d311011d619612d90c6b057096c86a5469898e51a22cac2f330550d2e1a58594a68b00ec21294e7268a026ab83c03b084a5c1ac2ec2e523270c4c8c957ff80765ffc46c5615897a1a64b8d96150b915c1e4dd8099268b20ac0e4882700a60362066c03b04ae033476a9707268a617437184b3008a539c29481532b9e120411c9685149a2f3c24f801904ee1a5c2ac810ab0c7019423b8af8b0c31204284585f861a161ac2ec84d2001616ea7a98378a2644f2b83ced5019a095c06a803b2e0e1b8c25997fd0136383c413866d09be60cc59b8dfaaffb1b8c25997fd3067136cc1b57fd8076026c41581c9104e230c8c294e72ff60c3c7fb57079daa095c06a8dbd2a8a4002707c5131c3523c613b9850865f1374bfe430f80765384197805309a65294ab5858f231e045410683c31c1e0c3c9b288f0a3270c4415c4e0f865e014c88780b10416464a2a8d7071c0e180470740d1897a15442e5878901a14c2698481f2afe32194100533d84ee1a643ce933c8b8b165c0be85c4ae4700ec0ba97232c9d21560bd840b03e504e642a8138ac9f1dcc5824d09894e172a088c4cb1e51033612b8949019a0444426913b0902573c28486dd05ba0b5c8ae829d1a11213601d94f48a2719acbf8411192923cb2066c25701aa252401d84251e5a3864bfd8a6900a604bc413882b29ce46140e4852929c20cbc11488090a260444aa2913b019a04e49b2985b22a6134cb279122819b144c066884caa8b29a401d98332a89616eac5880aa327044c1e19192b0b3135ca07561582c25852a1ad42528695b7e01d96df0c4e10ecc2bc8bb11b653b29c1d85727064d6ac2bc4cd007660bc0e3952ea70707e49c141c7838e0744a0753d9916e23048c2882527b1615621c85a78cd6169c44c56df8f4212f4b6f87a1097a1a7a9ecd4e127b2443ac29c289044a0b92c28c7a12075613e0cf858eaf431924bd0584d8b9a549c2c7918f041e458c4489640b0970c7415182eb30830f3c366572dae5a431a151c2a3308161262408504b08f0fe492857f180765fc2c22c1990b1d573e24095ceb0871204a965841854e0c72c1fd64b307b1284a5b583b8dca490244ec4db307521b63a7889d10d960ee23a9572b0730454476583788ea1402c1ac4d12f4960ce04d882911b2209c8c284cd2ff648240e59524b06353b4c17c4cd11b2235c46d8829230a072493d920903864d72c16c77130570fa41c058298f5e47b43ee87df1861609e319975b10ce081297ad13725ea44c2c12c5a109594bd69c4817525e9608e20b86e505d160862348dbca18718cc861581f8ee25e22a13d40d09d65b3403482a5028e4bac2089426b03b24dc46f952ab037169c21c57ab8c665eaac0cc60109e5298e9488a63250d41e683c8684b02f135c44a58158ede5e22c09c01b00260222c08c06508c1603e3c6879f1dc61c1429d855d24ce149c00c845cb01b369cb3e8e088cfb198c33e580b89621722c04c16f2191274e4e98f98b00f05bc869540f80a6503ac02c1751c11600e36e980189be141a57fc4df15fd5d06ba0952aafff22e446d843b039255d2bd7c14f02fa1514bd79534affb165c922577d8c665df48dc57fb94d248b49ae53458c4e4d12bfcd1312cfa3e42a7ac4cd2df902bea7a824b05da0ba41128289015d41e601d9078afef139440388030e861efcaf8d36708ba57c48ec57f5afea07ca508d3672aa902be02993831422058440d81ef230a02baa7ac03b14d2014c413882b230a072403b8079025e0894a7a57f5823a07babf9c6e50a11465e138803b0c66026c417892b232d5fc614e97efa5da026ab19d63301355fb62949481a90213da961c19925855fae15387bf0d9153d60f882eb03320a24a7a57e9851202be0cc80aeafcf126c2498506afcb170c516c54314595f8e25894daafc301ac22e57dd82d6433e3b790ceafb300ec2e185c90a520584b89504f8962413abe6c4b127095e8e26596fcacdb08bcb3695f8a38717fc8e1574f8312171aa85c1892a15527e298858b293d033e06781b8aa6b) (ReplayFast.packedGroup 6 0x2f62b83c04700be11fc045570184e23a1a05dc0bb1fd55bee52a81fd14c9039e01e816505e6039ab60c2f304115ad601c803d1c6545e60b782f322f2027ab3ec84526bd4b8e13a97648177010405d96b525c652ccb3e822522ba18cc8dc88bf10d2356612c8204817702ec02f8d58acfb4f6c05d4d5988ca293205dc0bb0086017ca598d592d82119404580832dda59f489e56ed88ce4492b6fd1bd247d5b06b6f96c12dbe356405d804329661244053824b04ea3ea431991b105e6434ab6fcd5925c652cc8ae4d598176010c02f96b508ca022c6ac967dab660b3cada4d598176010c02f96b508ca022c041822525c6552c6ac82892cf9356697196b50176010c02f84650116020caa58435084602248e88491014e09d416e95d9200218cc2338d591f0e0bcc86056b591a25ad2b60d7bf15e906c627581b0ad6b4b8c80d567d80820964c1355f791a23ac2ad7c0412ee9234602088d0aae312342f25437917610f29c1d74d1d35225e2c48896a5f718242fd8e60817702ec72752f58996132475652e381764a6ea588e4e914f576404740bb8176229cbcc525d8d3a1a643378642831b05ac80640bbad8202ea0a0c481271d02ee45389492036063405d925d028202ec0c69703047252cc9a390c730ca5ebc89e803b084a4bd20a0c0bb031a050492ec17b24b9050605d8141031a5c0c11c94b3268e2394bd7929b04ae4d1ca5992e32296434c8aa972322c14b8e453866b20164b8c46c9437203d4b8e01d8425105222e444c981b013d4a6eb8182370472267464040bb84ae40047a3818d2966229cb3e80bb081609dcb4e914b031a056401d81f302c2027c417880f2b5d02ee05d818d02b255c402f970f268e025ca59929b031a229ca59803b300e027c41488d9268e5c44472902509e54a6e370841725f532060ac929a817719ac0c6815929664d1cb8888e5114e00ec04b842519024e0c21d84390c4e14a4b5a81f302c2065404f8827112a16240f884bd0b861e6c34986e1031a056402f970f114e0254b6f80bb05ae57dc00a92e2adbf5b7c17155afa6fe0a24ad782e2ad6b1b840ac9711268e017c20882d905be474405e96cb034e078c91992670b0215a44e5c6fd139532060c6815900be5c3c9a394b319024a6cb5a4c81831a0564ab8805f2e1e4d1c04b94b319024becb5ac7cf2d695b7e11c8237061a5b1c2c056b5a026407ca85c7b10c02359a97dc1f30ec2065497d85770a71320620881e305fa3f740b782f319014e0e460883130e2027a9b1c5bf0d3d40ee20b81f2971b06249b1418d831a542c14488a7129252cc12b803b013620bc407937f22b92b2e01d88291172026421d843902c240ea0c6c2572a160a9415088a7270613ac0d8818d04ee5ad4b6f8acb27b50636a8582a1296655c423c865d270613ac0d88fbd054a229c038818d159a4f6a0c6c03b012e0aecb93818d013e20ac45d843b08722dec167871716f22e3410687a9172207f493c8b7cadd312f49125383aae2229ca59847911ca4e0ab6fc097245e063c5bd56b5897a165c3d097d8ad0b1e5440155f7897a12b434397d8ab6360f4a46558f91be24dc3545381862a4e02abac11d037155c612b950b054a0a844539867059e2f3aa85c2572a15548e1e681b8aa17017c8e884c5114e4e0e01d96fd2001229e23288a7270656d415282a105121384b42805f29664e3c52684650076542c12b95231f4e609c9888225011d548e0b1803b013e20bc407937f2eb64572a85d0711eae418412b863314c54e0e453846500be52cc526950b05120a8415293830076548c23382572df63e1c89291911365548e7c8905d227a095c0b1809f232346449bf550ba8c25f4c8005383a6225c329a2c78d2bed3f7e30496e89b5f182c8974b6f8f4a1bec33b4935a91e026a453c465254a08e4ad782d52ae107a60ca81e8909b36bc0b58db88b4f3f7c0b48fbe8b2b014c9ac43ad873e042a197c4b1065e209c45b8934861f165c51840cd8a8a542a057c0cd2f3202bc1d6830f04ae169cb3e93451c1221342ca45a7909a3e44c3097fd30191656c309130861f02bc066830e875b02bcbcc80cd00761b8c36b86e1114e0eb4a7a97f8875b033405797990dc61b5c37088a7075a165401d94ed11b2235c41491850132169c9c68163307e3e622d3c03b105202640b088b90872169c98b952301c24324205815903d22dbc0cc84790b1e444a2d3c03b1052026426684251f52169c7cc48a79d823c7c78c8f2f2b1e3cc21d6c30f075a165689893171f210eb601d94ed11b2236cbff88b903924c5c21d95751c110c3e76093171e3d02be0578ed52f3212f4066803b075a0c3cad89383013620bc41588a7117610ec31397012d6a5bb433686970ed21e54c30905d2e5a431c2ca913ead6b00ec04d8827230a3d5c7c896a90a263e7c7d4819f231a163c23b8f86a7070c3c1d6803b04965ad4313843b26b622dc0b091852dbe058c9c156df897a3d5c7c881692d523dc47cf87a109ae067ca2580b5053a3ea2b5ac24b2e024bbc12d91b3218d56c676a825710994f669d991569c1f1804834430f875a1b8c1879001007653d4a76824b11b220a404c89b32a460584b6f903c875b12f401d8e0f075a61a49ec809b105622ec21d86272d6a56c4b76866d0d2e1e6c179830517f15bb6c309836ad6b00eca7a93d9875a))))) (q (q (q (ReplayFast.packedGroup 6 0x180caca95990f62237c46b8e3d126e234cbef828916c606642f196a50b1238dca3384b70a82187ca9095150b85193601788cb0c9a1a2ea5f95768c9b18243018f968b9701ac2a789130a9e11bc2e5813300d6139c23891d90c92232c3268a530d15232e03584e708e24764bf085630d461504a9091cd239e0c5c0dc8b629083577ca90468baaee237c4708861126e076494a97de8c9b18243018e9e8b9701ac26586790d4626cc96d882911b2565448980830b964502237cf911b6e0324886846f1d3514ce2ff84d50a6511be326806b0a9e244c21a80c9226e11bc898464d8a9e19e435180830b9518de30f86588b9701ac273854108e25484bf091d90c3618fc2b191cd0e3e0c4c0af85868a670764b5288d310b511be0b189b3105a46f441386632c8a460c8e1842b001210a4299876b263a2054465846e8a9f032404190010a9e172c6bb8d9d1bce26cc035882911b25654a9596d91bd9172e0418da7010637ec041806b1b0225244d9846510525bdc46c95948a9f153c7bd854f019243742a7900109963a1c27389b31052236427b959508ca43e42af97e08a9f4004288c46d1292393a228c1671d050aae8f08760819303247de40cb805e5e8a064d71101920aac02493a5019612ec8eb92e90496189c800901b0cc659a2155c0c909a2400423580cb1c9e50648058451012a25640b482ab1fb9114623584d1283200bc2288a392291114623584270a9e495425b862712b2058480d86632a565d0446c8589139e55a42e5434f84aa091a065c0cb1fd50aae25c842d03121e844db854f24aa1a2c24e85ca8197032415580cb022f012497140cb855619ac23480c909a2109c80080cb04ee0d3c22881171d410d3e01a8189097a1e84c3588b7112a16242e440cb8196045c23484d1069e500446c88d711b6072445c866b30690d3e4688ea28197045c23480cb1176236ca9540cb806a11a421d80cb03f256ea065c5a301aa032c72842ab81920aac8008049274a45b433584d1069e11447ed434f8cd6134422880d50a224522155c34f0556045c31b42ab8cd6134421390c71c926194ac188271056230c44a81c9117614bc15546378cd61344750845188d25e64a00434f8b4611447278257069d144612e80ca88a326ec064434f806a11a404d88292851032e01a8469084e5d5ca95862f0c52236446b89cf11725d6446197892afa5bbc3a6851126f503267de900108a2020c0659711069e03247d392fd1ef50326235844b019252ac31b91d704f2406a31bc483220242e413c8255179d0d3e7a3846b00ae13449ac81c905e3236cb73420784ea475a065c083200236f4331842700ae11ac4a8978111b2235c46d8875265a230c0e4803304b2521cb4796ef00ee002cb3487530c96145409888410c621bda064c46b00ae1344213813300624d6440e881b0392207c43288c311b65a3cb7794010c9a192c33597a500160a6c06580c9069e13ec301855711de23cc48a889b05e208c41008207049618dc38b972d01515e9643a82470496475c7f3579991b2235c46d88b903925e92bc0c05712a24ffc9ac5765a53e475cb93c27503215bc619c97b28d73127c2ad86b8a86f50dc41553ef805e01dc91693eeabef1b84b9355b18dc249229fbc7a115954b6e304959a9473097cbd14451a00228e422892db27ee119cafb53f78106119c2688d811c76015cb4893591d4220740e484bd1172236cabe82cf2ca614a475a93f71d514b6e2288e62a4931e5425e96f128361a5a228ca3908a2045c04184d11b4e058c9244117ab62119c020842700ae4fe4a14882911724b6cabe843b1036072431a88c311b62024b779653022e23b2228ca390106373c0418041086a112c241825708ce539c04d852908a15d3646c952eabbf189cab44a39abbe5c44800976514725d94731846b00665d32bb2c46b0066015c26897650496095c12c8eb11c764d640e488db28025c847508eb50a821b843ca971b0a715a4e3ca85392de21664b495765aeca11ac02b952b11b60724bc0576588d65d3626896fcae5b058407757278f2a1a62454c16505e609bc3b888a8ae23020c6de55dfabbe4004b888e86ae43183427d5711a09211ac9fc8f7aae1b11ac8744fb988d24fe2155c05708d2010426884270d46095c33594e7013620bc413882b101e230c44a8809039222ecb9096b72ad65bbc288811700ee10ec14d82990ea6192c09a8635055526ee7dc90c70b46035474d805708d201042138169137651fc9ad88271056230c0e486352dde01dc2878535026223a44208808ae0f2f24aec8b6a8cfb1dbc33e4db7810636daaefc0831bdd22a6c1688a90d0939de1378e76ab8b187433b527d8e520c121f1c3e324f952ce023847f048551f623295de8107020ca59901c8177095c04d40838106017c05d847f1499020e02f80832e1e02ec917c04708fe0512041c0830176475c13a929f24b20642041c0831c9d0b3e30684f88107095c727808301760b3c02f80bd23a2127c24e8491008e11fc92c844528fa110c1e983db0a7a406c917818f27422dec34a8766859f017c15082a5008e11fc16754098cd657149bf408381764f5c12c8082a7af011c23e931e859f4c440444083a96602ecb83808304724f5c47290011c9e198c02f8039059e474424896fd08ca026c93b882f0c4e5022167c2cf05ae) (q (ReplayFast.packedGroup 6 0x14ca03952eb167175c866410f80ba1ef427486cd0d8e0a24324810eb163135c8c2889500124d92c57d2bb267562b627680c128da4baa991c415264562ae33184d50d555e7e213979eb15311d4aab4ab989d22ae2a6ad4c9105e20a4294892b11b25352c16c4af3059564620b8802a5635a54ac8849125612af60198abcb14f10ec47e85b6b14b1b843ca971b30e946268c4822f049a11949ee8204a9c708bca7158a389ee4ffc9ae58a191b21694abb5329a48e01ac99452d9806a072445d92d929c1508692380c12841627e23695aea827131c2359412b13b1c0c31f589b8a121a4443e436186c20abac4cc6c706c2486aa68c66329a1625e24f8696b12b14a422058938dca62462328508b0fb0134c3e587f895e61fac47c529285d4ef626c93bcb11b11ecb28588ba4e61612985c04726154aee00892bab1130cdc4ce58878d760f643e55885a71a0ac2c41c3cb07ae07c2b63c3d72d8d62060ac8481011e1424c418315068a161c2c2851b2a9a2cac28184af31024d1c02f8af90ad247642a986fb28f162062408159011e142416b821331020abaa1bc03b286e027ac41c1590902023ca398508b1030f2c1eb8fb6a8e70b5ca395495851a5254ace587d88f661f29b6c16726d906160c29584b0ff11ec281587d8a9248c2c3dc06f0c6d61e630287b11742542461a46bf8d7e087c31b56f3ade605ac9cd8901000220c4a0a40d19dc60342c3bc16313a226cac3ac7950b9161ce2fd858b0b6a46f4c38c8dd2b2d54d62b792cca3f747ec0be95df2c5e54d2a4fc173293d61be414986881b300c406c533588921a5c2949334b0db4e8443e56938a825a4ac34c02f2881619e30d91d8b0cb011c93b84430e56187431f585b8c364b7ac1ec295059158ce135828d2c654c3e216800d002e4c3ac1bc27b1cfd60d6b648696b06301948ec969f011560be44282c8b05b11f4a965827830a478ac0dc6dd2f0160361e0887103f5601e489800d27294f462ce859f094e13a43de86d32a061a6c363878f27a15ffe14680b4afbb59c427b53e9851a4fa2b93d5e511b220a4b93528d8c12579446c8add139e4a32be1c27b0f2e540a959c26b2c0220bc416892b237a4acc24697dc907f094c14692b3107e5a9abcec6d50a0d50ae1ab87652f39188610d86210cb54a2e04e882f105a24ac8de928b0d053ade12697c299771ff43a246158c2a50aa65cc16f1d6d32ae65d8cb90fb632aa687c2611a1d047e08e811f017d5ff63ea8c12aff360a461a57e18cde1892a61c5772985147e09180f50a3d5f4e30384faaf6710b425b9446a71b47441eb80bea42b48549c68e62a42b485475081631f3148560b39214af4b12f43ca9502af3305e49aa571589ce5c52bc0c4b52c8d0496291812501a55d5e25f974189c2141ab24c0532c915cb624a8506ae4f0944b005711807253d2a1dd43b2d1d5bd603584e723b1577e0be814f2bbd5bbe25d91e6ad831924b9d56bfa3024dfa8c4c22f23115a46a95968991b221d48cf5669899a443aaefc54502114626029918929c156fe26091e6ab7750149d6558f82fe5612ac1c2510a2555a633684bd288d551611d8086aa2b020c33454f98f2e09f2570cae1058d531e2fd9688a98301acb6c54bf8fa21ffa9adc03b26b6026c0b094c0a92b4fac162548980a65672a14c609007e5a44298848529294f9e2369544a6f7119ca28531d898e531a971c043014d4b6e0219624a59f01749605295851a4b3a92ac22f049a2eaa8c1d1812eb545fe0998b689fb711acbc04f9197e22ffc1b48c129c7b4fac8264e39891a16e26fcc369290d36de2a4954e9b4b2364a4488d6838f1334017846b305e53e427a81c724f535f601e96c09af312ec64bd1d7253e4b5cb934c85a7ce209a544c04b2729294e3bb95be937711b40574959897a4d4a48ac2a909da19b436b86ca91df0d7412283ee9083325c1b48c848d17300c5fa835d181511be13d80aa819f03242379001019e3a4c0418db51082132c48a868b2225232e8bf935e9083020c420864d21b921066f397db12911a2e01789b708ca28e2067ce4f019e01ac80089130d1601ac041955508ca25246d9468b8996245432690f100d6139c33184cb2aaa157c23284632a8e13dc32487af2b1d033e800846f1c9e1a8c06780830d16210446c882928852106aca8e108d171934017868b0c0643e2410c1691fad19362368948819f013403584e7085e025406745cb904e52da03dc82100f5153eb228826819f1524238844723b257248e691cf00560c5c0678b6288df198c06480830a9e11bc26585cb0c9a367c6bc89b325b620bc4148df712562364aca952b1bf21194420464d8b9603242a7846f1d26132c48a864d0cc6232c4778f82922b5afca0b48ef805e12dc2cb8541270a2ba43b4816104e22a22465c64d0996198c4d992db105e20a449588d909ee11948898841896e150442093848c9b19340178f85297e5652326c9b310522364aca911a8b97153c03589130b9611bc2a780c9010611c43268da50c065654477858b1196368a326c471010619346bf8603119635f42c5957711df01ac27391d90c925f842aa84cb11be235c49b88d32fbe4a542f1464d88e2132c04189b325b620a446c959511965bd22e5c06b0a9e244c2e5846f0a9e01ac27384cb0cf2025423897e123b21554324864d1c72) (ReplayFast.packedGroup 6 0x4332180c3010dfa034a681c7d71a0532466448c8d0fb6324265ace3f196a322c1b68c749947086c65158f1867210bc9b3966ab1df16c42d78b00994f02bc7804ca3844259aa62dd7391bdd31568988ea11c12418478f81c7222530862d885af1841314e6298c551946177c6584c558bb2175c6534c5398aa314c2ea8c5aaa3f01a4a8f58ed80d20a8405e58ebb1ce2e242d58b84b1d31ddcc73cb93184e16b461958e580d202f239dc11906621ceac71cc7318f216ac63858e18ae647642b4566b81fa59aa108c21504212a6654c85f0b1bf056423f808ea4df01940ac926eb15f162c2fd91e48d8b1b14221523b811e4aec91d98aeb1bb056403284792999636e35d82b0b0b319d4256539fa73e133446c95e4b04b1dbc5825801acfa54aabd5c59703022ba29dfc4d7277d5a6e3d890d4a99f461444a80b10b12533ab38c4e12481584e0cf9858ac0f461c9b2534180764d049b255a98dbe4342aa3c4d32a4e043c2aa84a725890cbe2cb832eaa7f02bc73e5343806a4d0c53454cb89c246caa15c4cd2ce213e29ddc875051e4eeaa11c19f27794e8e276805f01820224045938d023e581a108c21100554e263ae87c8a61f199cad44fc59f8a1b32967c4bd0b2e1e54aa985c90a520584b4d525789c6244c238930f00de18dc95751f58a9254fa59dc633167547be2129388a3cb14c4a6551b58ee642ca8d5c09509da46d2282c47b0a09279e2cb855f2aaa28c4aa3856180da279a0d4d2a503524a940ac81f124ae0ffc044856115993f0e3e083d70bed30e624b9422984b00cc03a4c05a14608bc70447198c6643c21decc05077a30e43bb87712bce01249d2916d096a45f41258c2520221b94bc090090e325d04768471989ae067c28384df09b6403c38c8ff29f7719ac9d14c39980a01249d2916d096a0ef4af3917d184a3eec8a487731872457a7ddc24b09c213747dd9015033e3b5a7ddc4db09c2137c2628ff920423b5c38cc66b0e3130966128fbe98731b942834c258eee3eea602c1171fb92fee18a831908392fc637c91f497db1c0c37f85a097d71b94bc04be38c6641c2567d1b916ea22f42468ace96eb0104bd548ef879e60043e848af8df21bfc3224623805207d438186ff0c46609227ec42f09f9210e0cf90128e330a7496744fd89b612b21dec4b5009245b408b93a50576579c06a809309fa1eb48fc87d30dca0ef442187190f561d544d88c3d18821d6426e84e1185e30140db8ba50bb249e4866835d17f11c66392871d115e301c61c83210e3122be38e872917f51c661f7835d115e1c62421c3bd07be45b408b8049274a1eb437284b50576024c42182eb01aa47e43d687d3180a26c44778bf90e5215643d58313062246ac3ac48ef865a1c3c4774843822e0ef48b68049274a1eb4372873307be1eb425a97810a0e142426f8761090247ba1ded16d022e01249d287ad0dca45f41de82db181d0ef68b6811700924e943d686e517820ef418f8331064615645fd87f917e10ef68b6811700924e943d686e5181e45b408b8049274a1eb437287d323f245f43f782d12c5e1fe461e9781096a579c28384e1036e0ef45f18b9b17ce2f845f6961310e24eba1decc0504165e0425a95e70a0e13840db83bd185e2e94620961312da253c421951916e2479461244fd97d630fc7e18c43137212d408b809309fa2dd4a158c0897d73f0c6218beb0a1151d631991029f87045c024917d274a3f0c5e282dd187d3f0e93c8bfd03fa30ecc3e842296eb01248be82df18261b9425a80a5022e579c61987e721aa3f0c1ae81d517fa03e45ba4beb809245f41698beb096a029416e8bc504164e9415d8c1d31b62ff438781fd28ea30ec5ba842323ca48c2c6dc10301f2309c5ba870d28e9356626b80532559218e019886290d735644359750a6f310b49e79378b1b312d4c2158d78b1e5014a3445c58a8a1712c6ac66d09d24caac69c6cd0d8e087c32d58d189725962bd9c4d702d64efabced65b104e505ab63c3cd08355156b5d8586944711f45119454ad1712bc23d952cace759f4abb541380ae504a988cb512f6534e612c92968a0313742804d3782b207aa666c4b52a593326259979c967709c4a1b4b238a625a2a589c543270928a6047808b00c64c42511c047246214f40ac987f011e4c2cb5d96728f0317cc2fa859f310d1df68af863322091bce10996c687ef1df4379878087e70cdc18e43f187ee0c1c1f94245864209141f849af935e4eba510ca2116762c4c2ef8a229443288459185d71451331e6638d371992177c6a04cc79a72331c2ea8ccc9a73175c2ec8d38b19f096486858cd80ca11cc02392cd011615bcb4f9810b19701749b2918511ae1194b2958c9aca650149b256ad884e015c23596aca34300cc11791a0b18f011c2398065011963161178de2b0eb18cc85c4f6f82d6058c7b757db897a61d2bcec4df2f395ede27197b6a9cb1514a725739afb65ce2bbcc1e32ef141be304906ea65b109c9964b2f89b22cbac61c24d233d32ee1a08cbab18312c4a9657c389825f0ac5fc4dd24814a663179298a753138c9d44883849a220aaccc4d52b314ab612992acb17b6204ada58bb8eba12b28c4d60d0d6a17c2431d2f310c64622a1fc22f22f54efe9df890b104e50fac5cc19f2c4162de2cb9464b09b4614461984cb16b11e45265407899a))) (q (ReplayFast.packedGroup 6 0x1f4c64d8bd717ba2f6c6138711246d30ae18b801b072e0e545d48c630ae611946438c5707260e0c1ad833903ca103c0a78c2b19362e665e98bdd17962f6c5bd8bd117aa2e643a787e128c658e4b204c2ba53e02a41818491092a12d437c85f30f9a0bfc61590ee81030ce407e808102bd324631990ae98c7321c00d8395072e318a634c4cd3145318e5d490a2973f638c5cf8c911a7d2e7e2d885af1a6516b62d68b9f0b5e16ac63145ad99ee33f42d68c689937098c632c2651d452e7e5cf8c64992316b469a4c2797ba2f2c5ed87092c8530766138c3b086e3072646c59901a5322e0a98302991309449014c8780360e541cb94fb0b8d31de2598a3298af006c1cb8393072a53ec62b4c5d80d22e0a62bd85120162ea65d498ea98ab1f845c84c53849a39ba5c1c317170530a624984a50d3d2e0e04a947123a1290e03480be93fb0bfc8a049fb88da5bfa03fc2572705006e00d833900fe0c5cc7d8418878f17641e3962293930dbcb2148719b2a183a39dca09135200aa07cc9fb13fa00aa03fc01b10e2290c5c189c901f21cec03f8989170a1c345c84b838ff2314a4e6c8790a0102f602f80bc9393273407c873b00fe5f141e68cc713922e2462e8c7716fd273603f80f90e762e42438c0f90e7601fcbe283cd198e27244c48339250249e45c18c8b18ae32dc64e8cb3195217644e68870970749e407c873b00fe5f141e68cc7139226246438c29192231545c14c29931201fc07c873b24f230a4643c70b0e2e327a614c9891392331cbe283cd00fe03e439d927918522dfc62e8b9118ef21c45ca4c2999361c5c62e8c28970733045c18caf197a21c63ed887098e741ec12990d098b32e4c62acb950faa2e42629c14f083d2736386871319791cee0f3962c81f3640407c916d2de103e619c8559003603e4c7d841e84831f843eb8cbe81f357640a9833900360904be28a912bb203f403f83cd198e0f7c639873b01f221e4052473b8672262407c8c55025e524439d857d13992e0e6578c590bb2330239dc12f139a15cc7168c532282454c3bb8cbd18b231a4652873b194127365c189cc98e70ce494040f981f20642638c5ff0bf640aa62ecb8916ee17645ca4c39814a0a0a614ccad191232c4438c73510e20f024e6d0b9209243e487889cd2201169e260869680ff058403f8cc700362624c7d841f1852390c2e38c3924ce1e543fd86cd0506169c638825d18e6317472081691f6131ce72981691f8131c683d82531fc231761478d0a98ab4a042244c2ba25e51448a14c29abb245b4c7d9430984317eca154ba982c23084c734b9f99ea16c467e4879892212542fb42ff98520bfc5d485d5173d0c0690e90cc85ff175c2ec8c2a80ff0f2cbe2401b85fe0f2cbe282ff003601fc2498499043231c217fc01b092a321c2b9849132020c0462e81bb0be6124c24c833900fe15f424b970d18e60c5caec82ff2c5e03f4b35814f02a6328c37c82112a66118c62a82df0ffe21e43e84c559312171c24a84910be663f417384ff0fea1b8462a8c531c5a63a48a94c73803601fc24984990672576417f966b0df607d2638d66b2bb1317600d807f092247441e582a12f8910060f2952280ff0ce417f82150df257640a7962f190e15f42b9801b092e1254248807f05be100418b822100d254cc36581bb0ffe17cc3e84401842a01fc16f8c870afa15cc00d849509226404b868cc723c217c465586cf18a6455a10ac3cb043a5f1203fc9c900366404c7e89892c5e171c19c95d9029e4a0410a8c8700fe01442be8573092a1244b86846505ce317427f840123c21fd49b3806918aa17c48a38e4f04b6638a10acc8700fe0ce410a823e86030ce40798300837707940dd401b80360b8416c82df067257644c49281251e58bc93c990123c65c346438465139215cc0a7815318ba1b943fa848328c206ec62985f51fd602bc7544c5d8b8e1b3c2b9814f2a660f3c7168cb518e231746468c7719120db46394c8d83f231e263bc5f518a631dc2d58c8c91df1f6c660401b86720bfcc8191e108021be4aec898925024a3cb179279190e15cc0a987ff00361f4410d88ef0905086e03784e52f35006eaec833905fe1becc81840123c258bc93c8c870ffe1ef42b98a9b0436054c4c49281251e006cc7896470905006e00d96470906138c231421b843663c432b5903abb249e4c80970d190e1b3c2b9814f2a660f3c6558c530bea455ac80c0f92bb163fe0b48fb4b1fb028c07e95d88b4f169c728570dae1a63ee0a795d8ae73053c4e1570dae1a50c28f1d1e32bb15c36b8681611312171ab86c3390ab1270e4e18f711cfa05c48644d09892e342273bd10104e239da643c9892e1a1ca4aec80f90b8e5ce2638cc71190e0db46504b1b9636431ac7cc5df07d963dea7b8e86ae7357640a794312e1a1cb44c495d901fa03e42239738b1eb02bc7274c29986a30a42ef8ba0b1e7393c7ee81691f7942dec7990b721a163ce3b9877121e550c67ee94311f795ce65c18feaae1b0ce417f4c5bae72316cb8690dca86305b48055147a07a3bdc86698c9218d38fe34e971b286138b62fa8c5321993396216868f8d1e18f2663c3cf2f8932363f09146938732344e18e2c991b05bc4e94c5f8faa33fa62ecc8d18be31a41b68c5c991b17d490e8cc706fa0dac6724c778bea314c63b8c8d06da) (q (ReplayFast.packedGroup 6 0x34a26a4c7dd0fb23522696cd4d1a5a1f8c6a542e78f420b9a1d6c3ad020d4f3e9e798d4a8b7513c34e54598cce096433f54518f061e3c58b544f8f161e7458b53578b161dbc9ab5433899a5f728d7c46d006a46ba815c24d20555026117803310654fae0c59850a733131c235940095931d645644c6d8d3a1a6c3b48627314d314662883b318d9048609098e0a6f354fc85c5337876e22c23a5c3e72f051bde1ac83aa8c2f1c443a586170ded4cce26680b1280a592a972c4cd24a523ee29884250b6a23dc47d8895117619849729286a61f2b7444c94330b6d4c1613c80aaa5e3162cc0b528f954a59c4a8e9283801a0b4c8e8525d8ede2a54c12524b8bf6162ca9d5237853a09649cc521d8cc6097c14e97ef00022e1c9dc52198bca0a243d786cca407099411795eca33311ac8cc5143853a543c8a196bea3c71334236944e8fe71fcc3e551b1873210728cfc2572c553b8e77185c2a28f13742ce84aca28711b402992d9106e543a897d38d037140be037865523b140b68d5859b0b324e84931502b851e50227e0d4d926993efe313930495c32b84c61483380a6538441991a884bb199c12e92189f6319b436b96f89deb09448cf4b1f89d21b4c58f41c5865a0714a2c48eb8e1a63e447587369cd30d043a2411b83a616bc08d945a9c7f0f5cbb04e338b3e17c2716c1150279365639193369a6b1c8c19d8302825704aca7f413b822a04ea1c8c391163134269c48a730d3933de265957899eb062cac24ce9899a132c7154ce3882e4a0a66ec4692ad5331eb2d8826998303ec0af4cbfa30a4e9a65bc66309b223525bac25d0c66199c8dc8b75236222fc1b4930e996b0964c4f451384ae144a659c29d0072095cbf74caf966e209a656c6492fbd32ae2c585fb25b92db609982f316d932a62bb8806994b11ec2844ca3896a6122650c4712de9327e999918125e125e64bc8a68993b20bc407929699171694bcf4c8799d2484c3ec87e30fca35a2638c2b12d99318e2ff96a498af11d4b7a48cb919629a2629d8c3101e20ec5a74c2b852a1364af74c2388da56f260ec3e7059130262d7877a973f3374671836919d52e1e8c0950e970b463c9f596a6970712c45194b778aa6115a54dc17f253d29e65fe835d18112886146918325e527fe333863308ce492a2ebc5ef07b604a43e687010ad103fe236803503f256f207ec3c30226184a079c63b26f1028e2368c688103014c954401b990e175c00d8393072a0e5c19c808102be03f407f80a3175203cc7254119986230cc3ea8c3481e70ce400d8397072a0e4c0798c870102175c0af8119081a03fc5d482570cf640424e4c6e32d7246ca08cc01b07260e542eb83390102057c07e80a301fe321c0798383072e2ea408c8bd116f62f745e58bdb0cf61c3491b89c88cf72f7433d8bda8103020419c814f24451cf63f0873c91db40bc638902c915f094c12f8e68907f00ec53c843c8d8b10c421684930b92154a2ebc0810672054c91144998ece2c5a200d25d08450bfe3ea8bc685cf3424585421587960b6421041bb8d8a190a08cc25718a503ce00d883f01fe0e541cb8ba9107e03cc07e83390376046400d8397072602043968cbb107e03fc07985750802053c1ca85c701fa15f419c82150922126424a85f320120bfc663881504220b9a1fcc469222108561cb872d19760e4c71f84430845046608c801b072e0e4c040872d197620fc07f80f30aea10040a783950b8e03f42be83390796085424c8a9b13fe3bd48048e3f0886288445787f30f99046600d883f01fe15d41fc8b8301aa0e541cb8b77170a2e4c5c38b890232175c38988ec9707006c1cb8395107e03fc5d4421587960854a384401885a10cc2498e3f0c890fe641f80f301fa0ce40ddc3cd2f8a06ec03483cd0aea053c1fc8401102a13ac2f884a3170520fe0408339244520561e787f3084111464fe8e5b08a238ca040d4fb010119ee3f08bd4827f199c41f40819856020440a80fd088e006c09f8c5707260e541cb80a3184639145cf8c1d0cf63942611c01b072a30ac1cb8b8b184616c461d4c2b902a03f400d813f190e0e4c1ca80a31c95309e75186331d05205600d8395072e2ea440a4bd384a6480a40acbd304b2006c09f8081190e0e4c1ca8e4b253e20525e9c081190e315c00d8393072a0e5c6138c2b17a62e7c40a4c2b827e02046438c5700360e541cb954f18552f4e2058395072e2ea45e94c2b97523a8a613c13f18ae006c1c983950672057c728804301452f4e12690a4973356cc75049fd93fa3de40b1904493fb05ac0b88f50831b06347df48e384be4522350c469129104fe09f801b07260e541c1839706b6095c5cf8bdb17ae2f745ea87e1184e587c350413f80360ce44fe813f02be103c4274815979e2f5c5e884371fcd04fe00d8397072a02045d48575190e315c1c9838301aa03f42238257179e2f4c5eb8bdd17962f445ea850f0e221d3c21b813f21e6238c315881493fb0ce43918c8a810315f400d8395072e2ea404043f9985663b2040c01b13fa102c04085730036102c19c8393072a0fe46438c5707060e5c1ad97c5014630ac5cc825704b23a8a615c1bb037213ac93249fd80360e5c2b98395175230ac6638c872f8a0f342fa89fc9857006c1cb83951752318c6438c5707260e0c1ad8339062e30ac04084210146) (ReplayFast.packedGroup 6 0x352452d97f306a6214418d823a86a7137454c413d83321204284850b02b2023cc408129027a1bf437d954d1656140c63b84b514460d4c140896f0ad227cc2f786d10dd21cfc2c3872f0e4e152c40081e3081e346c86889c318a231e41b48c6a92df0564240808f025204f437e86fb144628fc4b74a23890214240ac808f03521b742b491692b850d4e2408159011e142409e86fd0252553463b86fb0a16620451f835312de15a44f985ef0da21ba439f961c92df62f49d9963686a704f437c8159090204a437e954d18ee140c25a808f0a120d4c1408bd316561bec4b795c324e245a435a91732b4a1b641a2833d0f5a3444694496f825204f437e954d18ee12040ac808f0a1261fcc40850b0df615a44f985ef0da21ba44b78fea86a735a41a9496f890204a409e86fd2a9a140c25a8c7716561bec2848159011e1b64bf9873f22d2161cae1872b0e4e152c2b485ef100218cc0f1840f13860a1c68d8c7487e7011c9184355abce393a09ec13d02b20d5424083f30e865fcc094808f317a214643781be827b05641aa84810a120fcc3fe81f30fe21fdc2b687432fe61b7c36c87d30a1634dcc09808f038213bc03885cf305a137466693b3318258242ad91d324a2108c57c862506060654382835b0e8e1d9c1c6813d048b32245e98eb0827b34545ef82450c22243c486885115161ed4183830b077604f46254245989a345c6918d3301c609121f9c48106aa5fcc28486df0fa604a469b8159011e4aecc408a37038213bc03885870a365534c3f8b2b0a0638fc2a98493096a15a406a8045149a173cb0485ef042249445489323100205ec1c8828723e61d1c68d83f317be1ed41e083c51a0d0fce4b6896f10a2244409b861118990d5609484810a12056404792bb310228dc511830d0b0e146caa68c771c7e2cac28185d70ad2154c24984b5035206bc0228a4d0422494437483f3067a481408287a302f60d541438d111a3634a686a8d291a5938feb5092710aa52c0e69b8317063207c458183cf14b638fc37e851b30bd38fe2b4954d0bed296e2bf8a5b0b0935a61e483d31f6d34de24e84950a05279eaab89e69a3b20bcafc4c8d842638fa49ac03b2acd18fe266893481ff1504be4404f809e36f431f80ff20012afe23c86532b8103fe07f81631f7a130c0b7969d1fb903fe31f803701fe3f4455f8669191a58cc76a4c8d81fe406a62ed48f2bf12afe3cf84c295771ad44004a3989921804519d48f2acd03fe0b0816f02c63ef426180ff0f3f49647f540ff9fa23f74b6290130f4212f401b84c901fe11942338ff72e66172424e95c10c92194c7e0901c8c7f013c0b18fbd02e2035404b81610c7e270c6dc81590902023c0f9822507be102c7e68263242e57e231fc04f02c63ef40b08dbd096205642408d370282610c519808f03e6142424e83cd301658dcc4540e1a30a198c44a80092351032e20786e8809f058c7de816f01aa058426180e101963f740278ed509c24e3cb38879f0c7e51b4060899da5d6051cbd8463f8c7e1ba47c497c88f3f13842058abb03de5fd40ad81ab24ca4baa027ced50f425f242a0980b093a128c0388097271e15e40f581f3034e101c64681a7133a013c62e40cb81964002070c0cb01c240023c6d7332e6a14ec9a240e1898605843c68a39193e00dc3cf80530986095c55f8fc729ce03849f74abf815a2bfc0578fee8f3f014c3cf4a39a64e61fa3cfc263157d1e36232879f0f1a31a451c9327165528e664f8a3898d32bfc7e84a399fde11a47fd479f88ca136c595478d845e1b9e14691ca8c7f1e843cc86e88197032c261c1712015032e0b78fdd02c63ef406585412f921e843b4816115d2165c31f80370986098c01b863f02c2058c7de80cb15d2165c2a097c90ed21e8426186e704e23f4a261d6fd0992130c80a46e788161e342a097c90f42543412586e704e23b5a373c40b0dce2aec81282e88c7f032c232846b096e05845748541093a110c2e39521001a1e843cf863f30ce3fda1acc263287d032e6b5835902c63ef401b80cb1fd603feb6287a12f9214a4a7394810992098c7e740cb86b200dc0b18fbd0196058451c8c691f8e3b1c2669253117203fc21d4c69806e09ac7f68ed723c655f40708c689473032c04d882925ca3b52065c4ef0cd23f1c7f6826b019640e4b7e8fef1fc61324bdb8fe886b3058c7de803702c2102c68e83590496026c41581c91ad635a46538abb025e056c03b971500a2015c9238ff914723fea6b4c09b104e461426680532ff6573405843599a3a35a43cc83591ad6102c37380af1d961e36266805318d253b409788d7258607b2373c40b09de1e343735025854a0a840a3478d815a0aec154924705c6014411293252b721324a3143599ad21e3420584ef00e235ac81282ed05d20a941ac83a7066e5c542418c1aa04b02bc7658053289a614cade4d6988165c7468e8d6b1ad240941549247236e0b8c0349888a04b02bc7658fed04be53d26b4cd691292408426597ed2f9135a67f68a391fdd347620584bd04ee1e84b6298a52e3a34744439491109e35a46b5c46d1fd535a6812952b11b22b2c7f48ff10c021ec46b48d6b0fc63572a48c6d7289540967f79017204a2b2c264974ca8c7097c80a8ed727e23f4a0dec315062206f26a5c0e505e935261a183450b0934a66a48d2b0faa)))) (q (q (ReplayFast.packedGroup 6 0xcd41e48383083904e625284a30792126208ad01f022a2d5c3eb8b30822b1ebc80f84a30926005424d80270bae0ee42be857713ca15c459c884f161a170c59085f1155e042c2ea811501c60c9407b8f9711e6182c09c43b9a4ca175c1dc8af68baf499480f87d71652407c3eb92650bae0d043d784a50946124c21680150936009c520857d0aee27642b8884f1602170c58a85f1153a042c0718f9f1f321ec42ef98ef0ede34c47d48a25140a1a7c36b97789483407c3eb85d7148231345804a41a03e1f5c91e843715d5175e3d78ad1203d0c8619089b88773213c5a4923d086e2c34390830d14950c8680f87e515c60c845b28b35310e1be41868a4086432b8c19083b8876f2bec5a6843716210c8680f87e5247a10cc2178b651502175c1db8b1514825aec427830d13e62ca454e8721165a0c84580820f086e2bac2be89d9022a557a1dccae3203e1f945408a2507722906520926516512906520884f03fa2a721dcc3b7203e1f9491e8433085e5aec427830d13e62ca454e8721165a0c84580820f086e2bac2be89d9148e044c8ca40fd865610cc21783b901fa082c4d689f313050e361c6917096832d0421b8b08a58763bc7cc4ae3a586407a56fcb0901ca2a9a568cb6515c62b7c3eb8ad0a11358d40864b3596ae1f945984adb966a2b6a5b0c0390c7d2cd65b08b3d0fba2cd25b0c7e70fbe2d825a9c5770b851916219842d0e3e19123d1c71d0eaa1e8a362c4a30e421b12457c8af2b564222082d01f002a009c082810d0af62d4a9b3c4a509360f2cc2053458926005405253278926005411980a705be107a992d70122014ab6219842f2559292e5258b4903fa2aba261c4c31c89197e219842f0d6e197a550d6fb03ee07e455052e5841a1ea25b2d2e516ca1f7c59c52e58fca1f6459e42b587b60ad26b4cd69053a0a3c77252c38fc626d2956c6b50cad476e18991daa5131d5458b5265886610b438f8642a4a315f4043523d885a3faa91dc2570c7d2d4e5988b570fc22d4a918c19f26c1485e128803b051a4d2a902c4d306a547ce0148015003a009c4d151d58946126c2fb51d380ba4d028c3c493002a029a55ac3e520e924f6397830485272a4c1b48ab48467124c00a80a707320292115c22b046600d48f184390876017426689512876513446b88db132a0a4c8c288c3039224f4490928924114606444810aa2e71294249827728b54096112812f010d3f0629894ea9f6f08bcb564f89885a10bc62d971e9edf09ac8c38a689e9f05fca5d4f4389d602542cf985881e712e40794f3d91ae461473dc29d29e121064208c8f86ba0dd46474e4b892e619271fc4b70a8254c271bc6df0a0d133e267805d033e02c49b48b429c6312cc36f974094471324c0c44c389863cf2323ca230c8e05a40b681651c6d38be51f89d50d8d149e00680110aba149c24e845c9ad3422c1468f02994f329c7774d33a79e12e4222461f8cb6197430f87c709d21b32110c0650442196a696d14921e2055c8a54d2989ae4ab254ad54f10fa14a43138a950b71346eb0389b29a2f011c23f8a289a2b1a4c3fb87ac991b0d0c646430b8baa2a2c8fe9623061653ca604c7090e923022688c5c125a9341e1e681e308312f460718bd099770cf4170899894473d3c3238e2f02e6397a323c6471ede288c73d46479e9e3962309c3cd07962d1a1dcc1130772184a09dc50f0276191c29b4c898ff239a263cc69524790f4e2e091f287230f4c1c843b3871a0eca63bc045247531d619e82db08352c1e0f38b0698d70cf416d841898a31c7c65d4ab78a82171a4d7c47f156d2286a82809c90af1c3c3ed89ae82ef58a40bb88571141313e9b38462989b1c847344c4bb176515a5ebcf43009e392a062d37d01892f46192963093db27b44fa81fd14112c0e79e804f1c891fce3f986f91cd103f610780fc877f044c1df4a99808252021c9c3350726106a536c21f0639296e546957e947f1b1c10f86cc946f5b24a1c4a2382ce05b4718496f84ea56ca428c03904da026a3b3c4b908851886310865b086600aa38cc47b095e52ba373c4b114d919ee94e829509b24e5a285c3e7049e5e9a1a9c26b051a58cc3338001048e4604ace42178196412209ed5b504265a02065c0cb02b21204047813d23aa142410b8b0324a253340f882e10a160d4c6448eb08a170564240808f027a475428481f105c2085c581925104760c6c98581eb096631dc36f952d14b6106c2b48399073a1bf438186432d950d4e0ac8481011e04f48ea850903e20b8410b8b0324a2032c98594cd044a62f4211910105022f5c83e94f70dce42ba065c1590902023c09e91d50a12085c5819251261653340f882e10cf22f4c0654217890214240ac808f027a07c417091d52b86085c11d40cb8cf2056409e81eb02c21204284808f03e20b848ea82251606494457c8089299a00b414080cb09be1b645958a5b08360e541ce850b0ada0d4a285c67905022f245e8867908460a04333850b189e21ac0718f668a1719e43be950729ba1c621a9c67908462f5c33d877c819712042848159011e04f458191d3019612040ac85091a6e04f40f881eb011e4754170925115f253342859813032a276c20d835109621fec3fe87670b86108c2c2851b0a86189438240cb82b2023c0f882e1019504f624085091a6e056404798bd027a) (q (ReplayFast.packedGroup 6 0x1ebc252842d002a007424d842f135a266c7c48089089a3234368898b0d4e0454881444d935a1ebc218801d093610bc4bf91d50242268422685df22350cce09b874901f21f4c219842f13e600a400a801d004e1ff41998f89011226b44da89a30e121cd44a58a8b078e1dfc4bf8c8d13150e1e2498015014a08cc583433381f21ff419e81370e921f4c219842f13e6104c2168029002a00740138483010a01c44d689b5134625dc199873d129625545459211078e1dfc4bf898b079a1bcc4d085d51c5a0f040e081d1132610641c3897a8eff1a9c3d9413781f222343bf8137137a239c4cb81c10052005400e80271346073450c897e810b10b4217808491cf00a400a801d004e239a042c085090504de3bf89bd01f210b421787f113d62664241808500e200a400a801d004e26d44cb89a3131625dc19693370e7a0d6c1ba8955131e484419b82fd01aa04da4ccc9eb01f21fc400a801d1f1202244da899713164cdc1ad837706ea25ecc80898e8eff104c24d801d23a2084c3bf89bc91cf265c4d181d512ed22363fa89bc911709144c347a9b10a0aca209c413137203e44d8807f892610b400a801d093610bc37086e505ae0b748e88987014e4c94211807f135602bcc7b4413937203e420989b50f523e2437297e68f53005400e87a8882726e420980f90e661c24403865793060aec219842f0db61b9432b8f89135a01c4972441381f2222c20989b49117005400e87fd2fce3e243d4d2510115104e07c8413081a260c15d870911160b7c168898b04161ea403897e71f11222e4c1898703ee07e44c792811355214e219842f041608344c5916b135920561ba8363151d0db62cc836c864b00f419247f3894e50b23bfc3d931b504e61e781388e770dcc647471b806a54f2185c7d7061504f6041813c8e2b060cb0c46c584f64faa35cc71b1a95175e21891468b931b6c671459388fe47d218cc59706310f1e3eb83c68af7139455f452f8666292224cc4b1244911f638e8c8887e711f41f9441d89ca40ba1fdc3cf2f6903e63b480f88773121429743b789824cd2087c4d3021d0ebe24e972c8727198c94c43898d7a4ea21c1c49527a10db638086b8864b09b48bc4321b136475a18cc4b12ebd0b6e0b394288447132c16740cf8382033a096c4d50b250456b76913c8227109cbac410d937203e680f80f9071104165508a45146a07fc51740f986423134082810d15e603e41908341022a2d6c40a83cf083a45cc3228b41247904362be8577020a04344278aa6821b0bbc07c8321068204540828b5b102a0f3c20e917306b6128c2498015004e170c085810d160227640718f9931de28148d88a6b0c8a07fc594410d8e2a2c244f085ab17a2038c44688e70ae214d458e4105864203e408a901f0946124c00a849b004e041408682ef02262cf460f857d0aee27a42b885c31622042c07185f10b563d543028f9682270d044cc8cbb13360f3c2168015003a10bc2be80871cd2120c37c86dd0f950436190834101f2499408a82230226043408a812c844732ec096c84f1565044e4278a34820b0c841a080f924ca11940828113197604344c14113a4ca0c8407c8115247a129425183b715661c841928498821b0c8407c899905be26ac0fc8986820b1194190834101f2499408a923d020a14a421b83b7133232ec16f8a4503ee2992082c32101f2045408282ef08ca49941a0923d0e420edc4cc8cbb05be2a8451e41059cd20c8207cc321077204542518431093610bc07c8319079e0f341e4813907f62cf45638a2b0bee1c8c2b48ab3164a0da4c5940f9821a0ee41a0841b025a0054013810502260e641c990890732043400a80f908de3d3c37840f987320ee43628027070a4994096835b021a48f40148015003a0a0433c91f3044627d439d89f714021c543a785ab086e1dfc07c89630afa222c5e889be844716bc5eb412d8946124c0c185c882270ee4086918724ca30a491e801d093604b40b081e703c60e540bd80bf048a298452a8a65138e285c38a811303ca297407185ab086e10b42178c270076027c41388c32a2e3af4a938f8283cb10b421887210aa504b608a83b9021a4994614812d109e0eba096d187048a0e0c53a4105821a04148c38a6b094a124c34e8244820b04341dc83410836128c24983990726172408286c5141a2b7c961410da47a407c2168015003a10bc205810d025a461c9a28181274a0b6c0f397e7010e07942418af2825b04540868b5b07fe0ee43f9810d07721294249849b085e04b416886cb10a61a5c096840b050907960f287730ee2382c234911483cb4344863876f08ce11b46fb412d88160ee493c812d03ce31342518493002a009c2eb412d881604542528493021a1a741dc92790af645c425185c9020a0792086c40b07fe0ee41a081150946124c0148015003a009c93282df05b20b84614918724f204341b681e30af64ab4111831d025a15b42ebc10b0b8606522bdca7515660decc67436d8946124c00a80270b924cec0f2917114ea284c1be98ce83cb0db42eb410d8772499420582df24f2461c61483ff03ca079c1dc84a30926005401381eb0b920d442bd836d021a175ec6789c313e10db61b689f106de295a1b6c37d06da27da190c321132d0ee680f8389936a1f848f94383879e0e2208ac1151372407c3ea89b4864b) (ReplayFast.packedGroup 6 0x41c532837115a9041e0ff8986810b008c00d842d002a009c04288e703e6041c0fb87270f261c9439493490f1e191c4df8a01141227d40718f510c663d620fbc107004602140f9801b12f610cc2188ab103ed041e4d3901f004602140f9801b002a009c0f287e70466041c0a487df00364a2490a8a128467407c00d872702b9079601189968273008c00d928915b502160428029004e005400e89a30272057480f801b038b10cc2188ab082bb008c4cb801b0fbe071209cc023132e006c3c9871d203e04363f389b4810b0214b9c897a810b390c4bd402383ca006c16a8023066a0214086841a810b008c16a8085133e26241198139079a07aa011c2d50466006c042899f0e4e04e44bd81e50926005405284a5086600a4011801d0936009c4c782931346057417083c92452264c141836718e6261a0aec029004e005400e801b010a267c09c872704660a4c4d185a3131e07043e987ef137a03e4438815c85c30b5400d8085133e1c9c0f2901f08360d0494489b50fb626f216ac233003602144cf872703ca124c00a8139014a0e5c1cd898705261e841224293885a005421880271416154a119c01b010a267c393813912f607942498015014a08cc1cd8987289e0912119c433086207dc20f41e58926005409c80a5010a006c219843103ca105c206899f12f61c9c0fbc7050f0a390a0f2c01b03ca1c9c94489bd134e26c417082df0036407c3ed89b524ca58bc08241c5a51226f209cc1f70272006c1ce81e50b82064a07dc0fb038907de09c89b100361fec99341e5810a267a0e2c727023504e609c89b082bb006c80f93af0ff226d209cc1e300360e7404284a309361fec4cf91f312fe344453885c10eb61d544c789f9132626f42fb89870bb20d94866411b885a10c42e08552810b021400d811b07f604e44d841498e3a26d209cc6a300361d5421984310d6a1c144d687250e3a1ca44d589b5131e26544a981fa8237046c4de41378e4a1a3a08dc11b134e407c00d87db08fa26d208dc01b021b1fec4d840f9826e177a042c983010a26c400d83fb137a1fec939901f021a26d2042c983003603e43fd9273203e26d408d80852511046e4de810d8fb6269a07cc9830ae24d9c07c833d00361294219801d093610bc3f79449084250341a3830a81f31294219849b085e0b8416a830a810b006c394872505c210cc21789f307f6276ca2e86a306b608cc1ce839b289e09145338a5514a227c45328327041e206435c401b810a03e400a801d0116021c2bc899f010a03e400a801d010e022c00d86270af2128c24985c3090226e4232842d085e269c2d5913121e2444c02096c28037021400a801d01f2021c0458579133e18844dc8713010a005400e80f9010e052408687d30236006c0fb87351296253448b8909134e16ac4d589b1010a03e400a801d010e022c2be810d10024ab40ac85790946124c2e189b90fa61194209842d20c2428c8788997135a214c0fc83e522c656bc1fb411b93721c4c0428015003a03e4043808b02a605740ac857d0af2128c24985c308261cc408d81c502720e1c0f2841883ef021400a801d01f2021c045857d1369079690a8aa1073227b20e2cad503fa2a4a08dc085002a007407c808b010e15f42bc8731090226e408687d31362104c219843107be0ca4400920d0e0a0a4c3a387b90dd619e43bc8963129e1cdc5a281fd155503e608685d501f226c404284130052005400e849b004e1f4c4c189b90e7a262c32f89ad038a1fc43fe8645134626f44cb89ab05860ca4388898703ee25b448d89950d46046c1bb8363070a25ea08dc1f712d624244568749023607944bd41f7878e1bcc3a841e58ef645d42d1899f03ca03540819631131d07164d880f9010a260c4dc873d13161f4c2ea8029002a007401389b506621c2439b894d12aa255c4848911102e07dc4cb837d12f60ddc0e2897f07ae268c50f880103a616bc3bd860f0e8e173c3e8437d86fa269a1c2c993076602fc159437d810a260c07c85d5136226e439e898b03ee265c16189870fa626d438483310e6e25344848413143e20041be838d132e26d44c9874f076a45d4458844d2756267c0e088e7062633021bec35b06c645c44c941f78fa626d44dc8709010a260c198873712962a2c4d884130052005400e80270fea26f44d183c712fe04dc1e08993070a261c0fb837d06b60dec4bd8d07066a263a0fbc7490e120cc439b894d121207dc8ba8c09131e267c538897a870b124c00a83848e7b1f4c0148015003a009c16089970fea1ff44de89a3136a0f1419887090e6e252c54583c72c461bce09b897e870b0e141d98c388bab26c408686df1f1116962d2889481f326c420989b901f23e2436f85d48d4f42bc31990868bab10b485790870c66108c4d541378b9e175409b89a08c4302144c145df8bb225fa2b8c4a5002a008c00e849b004e10bc51f86210d8d113600e849b0f510a4e40a829286670a3c14e8ee8861727cc3654085936226e424980850936140c2408413047904de218842f025215a2042c0f90fa600a400a801d004e04dc3d78333089a02140e088010aee15c44d1899f134217542d5830b121a183a042c44d010a0ccc09b87af01f2128c2498029002a007424d80271002268c47385770ae2170c4cf89a10be216ac2ea905e889b04dc219842f13e6))) (q (q (ReplayFast.packedGroup 6 0x6440ed93db044a08ec163834521660b84b59476d8ed2024c3acc7590b6e162425684e90eb7470c769475982da3b2230ac04327450ee63aa8467086a13bc1dc8e731b020ece11e848307650ee621a8fbd09de0ee42418759263a52346d38f672f72236a1dcc041030a1a8c23384351f7a13bc241875b2146376483d8609291a015c0b688d911ae236c0818add1172230c0e4843b08720ee403c86350a5616dc3b686148eb7061426086a308ce1d64304948d11b2236c56e88b9039210ec21c91a30c4e0fb46f18d9102da1c2c2c485b70ed21dcca748e1c8eb308f42338c0517691d567de8755203a3f441fb948c87db523446b88c3230a119c02e98c92666463c2e683ed2a4d1d568a584672a56236443a98c321451d4eae382c88e931b5c3a4474f92762ae23a4c2770f16512a3a3c7b910051cf65c9927d16f91cde30396d08e6711fc0a992bb15051cc635c85a0802b00547a14711802a312a386c0151591049e00a8126825700540954211802a0842385c01523551c2600a95688e0f005499746c1802a1b02379c0152b0d1ae600a87588d670054a23468f802a51c21c4c01507111a0e00a86b2895b005425640f1802a03c2015c015005519ee331803904e2510c53b882710526284bcf465f94ee322c413465791ae565a322d815108a33da2d4c5ed03ed05de43a89cf2f264f149dc94870b520a2c0bb463da0de419a06fc041098e109cc618eb710ee162445d80df0871188612a92968c1f569445343f18cce09541f843ef85e611fc95a83ef17e510c626684308bbf597449145d5a7e609722d7c295289915c6300874b09e213e22acc467098e5da2252c0412d610fb61f682911239128e3139750893714c42da444d8cda1132249c7730c0e2494a92444d8da6043a21ed30f106910ce67b87730c0e2492218cb4f280a5b9a217c015097640b2216c1732495106600a84ed2786017c02193130182024cab481b9062a047caa244138eca0d5a206c9312e750feec6196d32dcd0fde46c83f590ea630a1f8d74b1af90fbe2a3830487a71dc4b088950879309d473f40d98066236446b88db1172072406c8438878f09541cb43bb84aa35f2172c01500ae11ac46b88db166e0eec0e4849d09d21b043aa8079044a0b943f791e88777015c8c288c32a1e5e84b4740c5a70e03121dac59725890d3606c812d2f150a7e12c8667053e5d6a14dc875139e09649bf96b7265a097414d875306990ece1178bb48743199c4e7886510ea1a0c6fc8208872f0a745c3929687231bf42d0438facfa13da1c6c783260d0e1e2c383290b090e16147822f049a2b821bec66b051e5ef493043678e5e0cdc181434787421562198c795097a585412597d926b6129c7df432d99a2335421b8cd286531cac79b430b806a10f2170c7d90fba310a077c5cf033e61e2075c6630cf5000e077800301d50b56a029422856f058c30196d08527490c1114233a3b60ada0fbc015243662ec3e641e588d646820e2cd8102e2369a0aecabb100d0526035946109ce0a246568462826f08bc854412188ea54da08dc39f1b2904361179086820f062cb0c410582d648c2081c4c728d24fd422940fd84ae3a8a051c035014503eea1e80f9a3de235a042d27902f634d203fc33d10de31aa014c295004f00ec9a5402380ba09ac9a0401d8b163ada00dd3c923ba5cf200ac023132e00a400a801d004e268c03f801b02ba1f9c0a4407fa03e006c03f87850f222c5a03fc01b002a124c03f80a7014a0e9401184a3005210c400e849b004e10bc4cb89a313621a4c68a8139136a1f4c3f68085131e03e49d7875b07220e3c4a583d312fe17dc4c591fd133e590407e89a112ee15cc8b3408580fe26c400d8493002a029405381390fda26f40118997074a34544da87d30d2600a4013801d13461ca44c881030f5625dc4cf874703ee58f203fc01b010a01fc38e81c5203e1fdc4d8407f8052009c00a801d1346008c4cb82bb003610cc21689b50fce407c07d898f0e524a2440286e10c7a26ac03f870b0cad03ee0118997136a0cb43f3801b275e255c40b83f507de25fc4c9839112f6074c1b983f0810b26c4086901f020e021400d8433085e1fdc3f681e5020a27cc08d80230036128c218801d093603e41c881f10bee03ec09089b5137a25fc4cf8293134103e60148015003a009c4d189b5137a264c07c980d131d046e00d83a31111041608d81e5021a041400d8729203e1fb43fb8433086208cca288705048a1d1c5378a2f14ea298453281f72c7d041608d801b086610b409b810485270cb447542338866339208dc01b010a0e944ef41038206046a0fbc3bb12962a2c07c87b4821b008c0fb8997021a269a0fbc01b0e3a071209cc3a513f1041e0838139038b05744d34139a03e04e400d89b10fee26d209cc107003604e480f81c5020e04e480f81f7003608cc4c381070272407c011873300364a244ef8804846708cc72b907b28a209cc819423384a23964a28826920e104e6399813883ef006c042802311ce03ec4c889a7132e1f4c00d832d039a267c4c7951912fe1c344a68391115a264c1ae82f501aa065c1d287971115041e00d871d020e26d44d3901f00461f9c4cb4107810a041c00d8729131d041e00d8793032e1c744da80d500361e3c3c987d30e4a1c1c01193af064e2534456828705ea) (ReplayFast.packedGroup 6 0x440a1dcc4bf24c615049c2869523ad080e1dc90b31eba080c9ac43b9853618341c291068537578455e428b8b9e168c106c3b712a1070e40e82f32fe104d63d0827b306e062c016986a826312fc3d0818b16b9031e7de81310a32031c14d85170516070c263852d0772360423f82590cce04d472583bf041a0a247548ab91d690ee61dc8e868a5b18241408bd317a90a2e063829b0262145c91b8eb2841b1dbcb0895e4826b460c8c74131818e0a6c2638fbd0a2e14643048e2902623604041828b1ce504c6714860909de11ac02b93990eda00cc46c88d711b639cca09887511860724064813502625a3c03c820d053d1466063829b1d41145e063829b1d61143619a82fc899f14bc3f4429b8536402c80d84cf0a1a3ef425d8453192e3f42286d01b1f7a402c14d850d1daa14560418fd08a1b1824263828a899f406c8058fbd07723faa229c60928550a2e946828a87c3010c02f8af515860a240cc82c7204a07621e9d39b22a50d2e126828d257d0a6e7de834b0536070c6de429b853636f2145c4c7084e13e414588d8877318cc229429b9f7a182426384ef08d6015c9cc876d0066236446b88db11c2504c46181c910c204cc09a8131290601e411483b9053621d414f43b9884e3cb48578fa70192457408b91b721a206640b6800b03b6145c1f0880a86973ef48a48e0906963c7c1dc8950869738248a480332cca428c02b846b098e109c7de84ef0192452c15482590cce10f487891d704ea43241e9914d0db65084175822500f25ab440e81c910ea4f141d088db0492146431586312ca60d2a21ec4350c66108c2418c18877f131c213858b27c2613a0e1d39911ae46148c788c32d1e083c23584c72906236c0e488d915ba500c0cd819d00ba6324304803329c24d7411881c326e10a2e43a89cf04ca5d44bc9975b278a521c31586310ed60a2c2c688a2877311ac02e98c90066131c46b88db230a230c0e4918f2ba2562cb47948329c2083c118889b124223cc2ab86f50a2a5e7c32742e58266584a0efcb4f052a38f2063c1df2536031a116c01127c9031e7de900b03be031c6c0846b00ae4e6446b88c32d1e19241168eb30cda1b5c48a8e2931922cdc2748ea8845b4e6446b918509de03249d68e28818f130413c80931f7a18242638427018e1b5c1dc92e70c4e114c1168def1b2217e49e781611c22162c21e984e845b130413c92e70c4e114c36b944b0e4a1da41dc866d01264e641df803305ca23642fc863915ba0584116875a88a7119ca4680412d550efe26086d704f2512c3b483b90cda024c304846b00ae4e6446c88db15ba07249ac803305ca3aec0c28758818f3ef406383bf1b7910fe1e38de2877f13bc13c83bf0c12131c2358057273200cca0988d911ae236c09a813115ba461446181c9290601e41148feb0bf2058476a958b31924dc21dfc0c903f3475c88140c79f7a1824277843508ce5234020848311b2235c46d88b9039210ec21c85291b7a189c46184c104f2131c2138057282601e4a41812f03f207f42aa8d131012160c39180c7109e1b84a1a422d89d21ae411643b9898209e499443b7806a015c23384c711b2235c46d88b911860724abe843b2906544c9ac86353071089e1f290bc83bf0ee43aa8e4f1f7a13040ef822704f64b8a113c0430982024c7f5847f256a4b5c29482271a660dfcc39901286ff059c0b68f70844f010c04990a321923e6430a8d3302ca3c7c8a08603099d077e7de81df030a5f0c1bf8609077e089a1bfce09180a45342358057006601e4101c60d2bc1077e7de837f0982024c101852d076e077c21f8dd91dde11ac02b98c9089a42a221fcfbd077f1db46de43b78b12162cc6a90a90eda3842101cfbd06fe012c26080930cda131c276870b0b1214b430481df0fa61b4c4a1854708ca500446c88d715ba219446183b70c4e18e49e78e2f087e25c43af9171274214342929431005616dc2da805100ce01a43b4871308a606e418e9503063e1d0c125929f032203540aa8537021623a452c82ef129a080c39a820d16e6301c1df8ba68a8f19b4aa7887d0a8e14f431c92b91c5d077e304861703be089e6ec8f670066089a0efc609098e109c3b68de31b4e077caf246178c12131c6db8465280250c446c88db15ba07242db861703ca46d483d46179bc61dcc70e452d9c12301485190c900660794130881d10ca0814100862705e64ba47cc437fa10e43c43b68dee845b13a48d684ac844f04cca0941df85e609841f2803d02ce23644708add10ca229444c88610b6a16dc104820106fe56840ef852d0c2e08b411383be8eab0ee47de87551c9e3ef43bd8fd10c121de480e477b898243c48a590a308fe4b5c93b8f990c4e00f4c618883101e089441d8b59169e3c7a3aac7551fa218243b68e1b0ef30fdcabb476da7324ffc0f247559c12452c1c290a287db0984179877307010ee67de87550772393c020866d0d46119c260877920161824a4688d911ae2b7445c843b0872189c2d3869b0ed209ec3bd876d00ba63241f68b3709d242a23bdc4c10e164d542c4941c8ef301043518467098e1b4cb7294812d62236446f88e115ba2214430900b263a18243bc877b07da3f423bdc4c1012619b47608f31030a1d643b98ef68ef31b4c02184c1262651ec97193552c4a03040cc82890d76092c34981612c0a)) (q (ReplayFast.packedGroup 6 0xe862cf867509590e3e01a96ea869b19a47f5434b84b20e82063c0c71c9d035e0418e72819318343018eae818f031c06b80c885e30d2c97941dd8cda4c0a06fd16d1f3d035e7de80d70ab2077406f820d87d23faa06fd16d08d6599c7f5804b0a8254a41068e7f04ea037c85481c92efd08363138fdd04de00cc23590132ca60e8446c41dd8cf212fc04986b30ce619d45169385271611247f5410396ea433206bcfbd041a45b4081901b00ba024c213870905e214d4c278835107620e48c28865110a2b9c46b81dd087e035a0eed7c30da65e9492496930496189c7bd8d7d2171035e30180d72ca2119427d40d7833e180c1a680d700860e3c6fa40d7807a60dc11381db03ba035c005438f9bb25d1467a81651bbd0d366ce8f5d1f02010cc1b8f6d051a1d2a178c0930e1211ac01990132c2604cc7bd98cb2ca1040e351813102050836106901b1daa10bc7f5420d9f7a13bc10682f1087e3cb4a8a8dbe85e313bc0898dbd08323b52106c5a30d46133c17841138cd23b5a068c80f2382237c491952b26be11949ee40c981a2031c10680c9246e4072064cfbd069a044c1c7852f09de032428c438f9f7a0d3426382651fd6012cb2885412a521194313838e87d349646de411389de599c4a88fdb11b20fa406481131d810fa67b3895111b2044e4e786630a8a289c2c48112869b10048b68fa90cf200cc09994130c063fbc02585412a523cbc8aa8bf12b8a0eda106c55901a3034480d4107897e041a098c467098e2a64b7283e9309a235a068c0c701a20834098834d087f52c46de434d8802314c28c420f87ea20d2098cfbd00ba119cc64820f29620d3425294b100ba3844098843e894b040c3068e1e841f3ef480e843108ce0174c6490a9078e04c483d410388ce0174c64804131ae51a4081819b11b2235c45c9185118610e421d918f2a4e18b407bc20f01ee2244327420d81a23ef410684a5069a407413c941f0066017429b804b306e0f1c7ee453788d614dc7c095bb2e4114de0998974894b11ac02e8cf5094a50241e3907a894b595c858420d88d601742d198c90419034606884ef0a6e3cb48ae80c9094a386492c910087f7131c1fd45379dae13bc33480c9204112968ae8385215d0fa626384670949089e11390b307d241ea1dcceef31863cba1dbc4bf01260a2e2cb84eb0959037e02b846b03ca4d647b340d19f7a0a2c068834d01be0edc1dc86030a6b384492c90f887730d34200852f0a320ee423296511bde0a3c021805f296a2f9a1dcc3f709f50ede1a684c71f7a11ac02b83b70772180c1c290a887c30e1484243b9869a1e5425f829b210e498c2a086390c763b8a1dbc34d21622af40e488db03f213d21a6c795097e09e4370971b0d3a080ea0d85c281bf01042338795097e3ef4101834d076e180c06f90a8876f119c3ca84bf28d2236445c84390a52170c2c4932c869b07e42338795097e51a446c88df11c222e44428861087210ec29486271faa170c2e3849d2db605841258e1b07c23cba101c04108ce168c101834d0c060edca95434d80e2119c21a84c709de51a4a0988d911ae04bc45c88c32afa520c2948555090615fa101c5a305e207e6301915481a30a2c7de84ef01a209e4a58820303f20ee48eb8df283f309e4a0f84ef08d6015c0fc80c91d824d640e488db2e423cc2101d4b10b4613bc101834d077303246c8434da962386a101c4ef07720324101860d0c063caa101c0570082119c263842728d2040c46c88d711b60edc32588b911860724b75957d290618d41a640d185163ef406882030a6a183430190ff24b2385a29ac4010ef214666ec9259210d100670d92592205080e14584c71f7a080c306838107f642ca101c4671f7a51a446c8875117204d420f85350a3213bc200907b07d2080a29acfd522c213bc200c3eb04071bbc60740d188d6015c29a80d10c1a0e1485940d188d6015c068829b2165034623580570802131cb90829b11ae236c46181c929064d642aa820324c615047b386390c76061c0684203a2da080a29ad0b107020a6a200c46b0b460ee426794690802236445c8134899f131c30183b72dcd1006019846b098e504ca34813311b2237c46b88db076e22e448188c303925bacabe948303ca18d429a907b216629641f487b1129a133a1dcc2f107031834301915a85e300cc02b846b098e504c08194690266236446b88db076e22e446181c92dd655f4a4180790c6a247a145c4bf1f7a0a2c28b82f104f20e043ca95530dc2100434c4381a96212fc28b83b909d63642178c3812aa614a42a08feb098e119c020843911760bc21c0c4bf0a2e0e041dc84eb0a5f364492c8f008a2f1e6c589438188ce0e0428b860d216614b61fb952a8a2f010423384bf28d2236443a88b9087214a49c2879b077213ac28b4519b18642ca28bd8c31d8d0e06233838111b251a430691608703010409893c7097e229445c84390a525ba49c281610ed21e6c1dc84eb1de23b1477c82f304c20e041f58f348773165c25f8093095a0db61b6933e851712fc7de828b04f20ee43ca95530dc21a642a184018a8210021dcc27902624f1c2e784ef0a2e0ee40648ed4877309e41dc860d23ae42ec12a8bd48a2f11ac2d184c709de0edc27a860d0772032476c43b9a1aa3ebc12a82f302665c1a145cfbd05160ee484383bf870a) (ReplayFast.packedGroup 6 0x2ec23c9c09120011e46311802b0a4a034a3bfc77f1c051e162608049014d1dfe117909c8ef7024478c477989824b8a3b6c1711e911d6e12f96008eb319c4516475584ce3072396d1410e9e4532391d0870cd23bba0bbc26b10ea273cbc9948706de05da121c46508ce090a364c5bb21e119ee12896908caf274c0b898088c6362148e845bb82ea3f5a2dbd217215d10feb29915687874b7c3e18e3283bb12f436981dc844327bc11089ae864719c421f42978cd65d1a124c49d0a7108d625c8b32841b389492c8e20841312f426742058f8a1b220e3c1592615031e3dd87832b2102462db8091018e05be12b9510818f20a446c96e48123095c0b78feb041a02440e386311b7a011c32b8039013620a446c84c728021194304816b104e46142c7918f0786031c0e3882d237a20bc4078869057619ec14b901b09721d9c93b85290c4e5a5c2dd820504121234191824910da08d233dc0470072026c41488d9098e5004232860902d620b48de882f101e21a433d84b90ece49dc29486272d2e16ec246824906d2082233dd01b0caf00e404d8827230a613c06381c70cf6195c708467b898e00e404d882911b20b3c33d86792802119441391850b1e463c14480c71c96210c80e8ab9203d18c60b7900a812300e410680c7098e59e404d882911b2131c04885c4841b095c063900b1f7a08343188dbc8caf00e404d8827230a163c0cc918f051219ec31a8e1b0e9e3872318c039013611fc0d4872d202511ae13b94a688ab1154365420d88d618c20b7c16f04ae18c20b7c46b0419000e179816f000518c601c9038818f3f442db84c7018e119cb6b41c5ac8a195a063cfd1018e57e4417880f3186071480e462590ea3bd22dcc60902d65b4206ec7771c7229fa063c0dd1d0e112c06380dd0b7252ccb338d808b73071406e8e2918a63aca0e2cfeb0b6e18c40e28fd124b246646de41c59fa2071476a847f008e4e8a0e2c7232bf220b48de919901ba131c6c88e091c320254276866d09724cac2c4862508ca4dd42dc81c51f7a1cd43048e110b6a4f3cc4a4625812a19b4276932b2bf220a446c826300721ce4a1e86071c2238749e7838329f253a22dcc0950cda13b4995858909724664afc882d237a03749ba81c50e6a38449e78d33002a1104006801325be14a44ad86250b721adc97b4735abf21cb641496d48e4700e42638a330e463ef4304900a8e47131c01c8723146657e4417892b104e109ca5985a51e3d1c8e01c84c7146657e4417892b104e46642138e090b4b199c2d29200839f073c85946f58c0218fa318c6311fa11a660ba964e8ceb00e405d464f8cda2c7a325c263007218d6303863e8c6315642dbc0dd1c9d16be207827c8ab34c54afc451985022dea098c50d03e5037606e851901ba1194b2881308a6f23644e7979285e320ec146982e8263402c04b844b01ba031c232813105e2146497e887d2a9e406c54d872b060a4bf47a391f714a63f72297c46708ca010c121c2431e010bc617880dd0a33119c7f543e98b1617ec492959685e30bc404b844b01ba031c28c84650096090c76a42f1812e112c06e80c70a32475c125846510fa12ec9aa817f0c4e14dc7ee83e905e220d228cc0dd08d636f221ecfad296236aa216c531085910c6a558aa523d600349238ec916ea3b2a0e1cb751fc103762258097018e070c8f580dd0ab23faa1f7cb751e75037606e81c3012e112c063941120350bc64328d7c81bb03747e8422b8cf210f20f2c6730f190376225852f038647ac06e81c3161e079402b84c709ee236c0e48679057613bc1f78669006a0bc403c85af0455079606e867903862c3c15d84ef1b6619a4a198d8881bb406c0e181810a32406c2db81c30c622b04ac7802d2a3a092c29b81e5045e207443288b908623edc06e84388c6316dc2ead6571da916de0e18b0f1b7914662fc92630d2a2ada0e1d00b012e112c06385b70386012cad38fdd0a32406c26385d48c5b04bc97c45b78b6e3faa28cc1c30b6e4bf47f54493828e55920e1c1c31fa10ece0bf846e85e3599c6c441c385e2025c22580c70b6e070c7f594b31da9070e04b844b018e14dc2db83b3007a2a6c8eb824b1b7a151c7ee81c303c9113639684488767112c27783b31bdd0bc604b844b018e16dc178862b28663fb21f7d6671b650bc629b85b70262130428c804326aa58940b082f107de3f72178c05d0b5e3f5c7f792f305e2461424688d7092650f47f8844d1fd114662db851910c636f2005c03d0015146605685191bdd18ae54d96748c2f010c26096250c2b064405245b78b6e402a2e2cf1f010638222dbc4c71f8214da2c6d19b116d155e80a94271dad151e1178fd08a6f04c47a34535a98a50f2297c097018d1466b2b8f00899f1714252d4e512ce5eba218c031049a0794117881d10ca5e5c7eb4131812e112c024813108ca031c0bc843102962be463b808f2576018cb518117047510c623284ef089636dc62d41318262025c22580c72dde3faa098c13109de129426795151e5a4dec777811716ea3bda098c4a5099e025c22580c7029605e498481310ab242ba098c4310262635c0cc8fa2899f129404b844b09825e6406344a5894a13bc225843d2035129622580972b7e031a1d0c4e9074110fe2cf84ac885f2dd477c4419a1ea2dd48654401a16e43da1f4d2f31fa1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c45c81c92afa5384295823104524ff203fd00100fe1e4c4488043276e3fda448c07f040a393c448808327663f44afc882911b2565480948919c9e01fc102889111463ef2453d12f017d228e02f847909da05648e8808f051208948e548918a2a01fa429d47d28791e7e23c96f48e8f496474741bf91a651f203fd0011daa1e7c102866d0e8e1304049926b0b12010ca5881bf112260dc38481b700fe210c809804100ca228c23291c50aaa214c48388dd2b29228eb2996eb11b2189c45c81dd0872089c20f852908f20cb203fc1bf040a22443a380930e1206dc02198372962019483488a30c0241d423c86d32f4a1e54bfb807f0115228e049870920d21ff45d048918f3e1d1c10281bf11464ecc21a804309ca019444888a72015224626080931121229e421943120261824a588fdd1fa22d0c23c965b10b5224613d8890914b11e48e248a3899a081403281bf20c24ecc23c9069238a17ec2aa87fd2d4a241cc38489ba7663bfa3fdc4f12b2d1e7e3cf8747040a1fec7f548918cda49ac27287e90d3e1ae41ff4853899a067c30185e28ff7024c02187fb08e634ca3fdc66d0982024c935804309ca019423991c5083a36dc2b187908e8f3b5410293b31c9e1d1c10287fb2026214c44681631e8d214e30188528e8f1e7c3a347fb837e3ef23a3c20527661d1c3fd8205037e3b7c4488f1f00ca52dc41691bd1e4a11e4b9f8a4d1d8122463fd8e28911b0194c5a4883a76608123a3c7fb0e8e3c023fdc20527661fec80548538076206626696d08ff720643fd820509ca393ca5b983f104e1194b2d901290331fec1028747276643c4272806508f247142aa8e8702d64efc87c47fb840a4ecc0df90610ff606fc1028e63008213340328479238a155483482570bf6026c41388d30ffa5a923a3c74704091fee0df820520921d1e0328479238a12e4a9a96588b7b183430191208a4b0104b754521851a067cb0144cf8c4e0eea0dfc1bf09436374102449b82b211fc43198df2616018c030823b0ad235221ffc5250b42148410d41bf837e400215ed28711fa126a0f4d131227e5c8c89b41bf840a07a425e82bd037e08140f484bd00ca4ecc23c857b099e47142b1855d071a38a440c80391e623c9430084c92da106fe10281e9097a06fc15ec1830af61e320dfc20503d206fc15e87fb2766393c7f582572a2220a446c901f2026133430084f8857b07a425e820509ca019433686d702b211e42bd808f238a0af491497330ac615744ac9321071a16f4a2a41e9840a01940df83ff03d24ecc23c857b238a158c2ae838d094249c478f8f25315e3b0233ac58b23c9128677e8eff1e0a19d426484a12af107a60f483ff040a220c3a384790af601948e285630aba0e349d9803b24e2214c8519141229a098c37a485390a614c4a6390a90c96455a441c3ff03d2081403281bf11061d1e03286d70e8d07a61ff8205037e07a44468f1f04ae01949d984790af647142b1855d071a3bdc79297231e6122360df820507fe3c040f4c065111a07a423c857b238a158c2ae838d20164ecc80f82570c9641ecb9190a8911b01940f4888388f215ec8e285630aba0e3487890870c964412429cfab0c963d9a3e1c1752da10ffe1028065037e0ffc23c857b238a15542b1855d071a4ecc9388e871c5213347398ea11d6a3aa471d86070b1614c4abc88d911be235c56e888511a616cc2f0824d051a1f64164438d883a1b4c548838d2fed0ffe10280650dae1d1c10281e989ca19b436b806502b249c423c808f238a08e42b182a3159a1b341ff83db03d11d1e13b96af10a62b3423c856323890ca688d8f870a62222a110c79321b908163c98ff6837f49640df41ed84c618fa0dfc22108e60194aaa820504421f0c25c965908e601948e296950c7218ec272841d155a011c2b798c7261a08ec18a8311067a0ca40df946f03da06543c5874702ba25cc80347c389725a5431c863b2cb214a42728473083a01948e28aad008e0ca49d9946f298605642b189af044a08ec19e896703da05840ca878b02ba1d1c4b9914d02ba42cc31387c304c645ea3a3c4e50cda1d1a3e1c15d09ca19b4c398eaf12e61d1e3c8926a84431e4c886879322260814023866d0e8e13a40ac847f046a1d9c31c822125be34cc3e180170da228ec4d747478f26081402384b910ca21c423f823510c64b5c3b393a10a522224afc882911b255e4441878b11164484369840f0e8d222ea638f86910757e441691bd1106446a444d091298e3d7a441c5fb0b1616d40ba90c090e31e4c749486f849a57a2436c473259a49fc20e919c840b4c0410248658992133478540038a52000a431c04708fe14f43b34853854e0ffc17448458bfa162ca49444382b252621c1c66d09d20e0c2564205808e12e436b847f31be08d4917844313de18e496f82a7040920660278cb91d71205e108823a902b119495243ed82e60f9c3b98b0529360fb2405c6052e5d202613d8b0a8ffb067c7de47fb84fa5e923fcd31526991fde1f5860b03b51fd6a0a8fbc8fe305fc9a847ef87ce0bc6178959c8aa71c0437c85528fdb0a3412695ee8fd35b243f445258b42188c292802a8fd32fb42d086fd0c851f165f684ac86c30d8436543918d720e443d347b5b18a41ea3d5c3eb17650da61b48bc48f531dcc5e2437786ee33821b4cbaf06d2) (q (ReplayFast.packedGroup 6 0x3b52157c147055b06bc3e385f48157039444880030cae1e143498201002a000c04984c126a6104c03f86570da6151c11e8049006605540bc80ab0c5a11b4ade8ef71e621ea478f4155883e2ec45e28bb317761f941b190d481cb000c072864f02a905be0b78ce684fb435468790b282ab01fc00184c104020054072804b26e618540e0866d01264d4c5f684e5258e18ec182823d02aa01b4037836108b2553c28e85a10ebe1d9436682af143a0c441e586b9071a1d142a38369178a2e5c5d994531785055627280c50ebe11c43638a3f238a4e44095879081cb00541008003012613049a984e500fe039436983910fd25b6c125827d0c59039615684e50cda00541008003012613049a9807f0fd2169ca1286b923f20e442d0878f0a3a0c140aa823d01420392156c0150402000c03f804902ab024c260935309ca19b411e87e90b4e1ae4062806f06c211642a381379ad62ed200ac0152cc2000c00a81370c9e000c04984c126a601ac02580c509ca1d7c3368a3f0c461e4409584712a6d04de9b98014818b13941ff40158006024c26093530cae1ee400a86570da601fc1008003012613049a9823d09ca0e44062832506e651b45e2835117620dbc86690d50c022eea062c003098219b4049935300d61fa427286570da60e4434f801500fe080411e8137018a62b40608b79062a02843c840c583222de200ac6570da601fc1008003012613049a9823d09ca56fc20f852b055a00542ce978d0caa194c35b80c50e0a0be40aa874106911ee603584e528c22aa435b97288a57000cadf8049012613043dc4137845e301409b87b50a5642ca3dcc06b09ca030455488a70c46049a072c739064a2ec45db8baf01ca277239ccb7d171607f45bc4657840201fc11e85471781193e8eb8691258d0c96117832486ff08bc818427d88da00cc1bf846d006609f411795bd1e623bdc30383e7140518b61258f01220a42e484384cd00a61fba1bfcc0506fd0dce0b0841f064a08bc3168373127a16b2316d0c91f32059483044cfa19209848514383a17243c40b98f7a86ff56f478f437386fe41bc81e8cdf06e6339a192d0a320f605cc7b342ef97ea2eec0fe8c2c84fb3bbc0d090a88403000c04984c126a6139433686d704f25c6c35c869b0e4a1e9c1c185a10a3a1fa4238954e839f0f6ca2441bf97922f2c1ae8bcc82df33f43ec8cfe8007000c80040e3905205ba05dc3e70c02280a001c0bb0006393a063c6031f79000e102800300fe031c071823d037e119423681bb12b2005c4c091c5045e481c53d9086837716642cd81bb1fd506fe10081cf037e25620e7c2570b32166c264803305de1ce40ee8601203d06fe2a3898081c7000c063807f01c611b411e81bf130208bc46e813681c7000c063807f047a038c0df8981045e04dc010825720622614b62827c837f139425e866d095a1c242cd8599037d038e03f823d01c61c249678981045e073a071c13701c50bbe31393a1021a45ea100c257099227ea0dfd0f903774e8471f40e388da00cc85495f904c659b4417934329ce04bc44288690c4e14a410081dd05de038c8ab8f9f2a360b341f390cc818f574c06389bb1f6206ec232825714d220bc4348feb1fba26dc71f84cf1e8d06ee264803304ae5bf2063d5d3202626ec12b8a69104e461445184cd00a602c40cc830e8007402c00180bb80fe36f2001c0030bf6393c0df820500fe031c11e80bb1fa1031e4dd80c708ca3fac25c866d0dae00e40dd93730cae49ec655882f0ed221a434b86271fba0eec7a340c78bf6132401c88e68007393c0df820500fe000c06386070c1200e411e83250c9e228c26680530f72237411795f904c620bc413882b110a46140e482cd241218b403a48dd9122421a3dcc13722ae1b4c5e0464f88da4c5c76a825727cd0c9683a903120d2193c11797d4818f06fc03f80031c9e081411e80c7064a224446e40c7886a11b4063846d11d50c9605d9086818f329c05dc22f1775000e0df8e4f040a000c3048607064a26ec36b80391146133406380bb09ca19b49f186cb0caa194c448915708e21efc3dc88e9028e4b7c2bf40c78dae139433690f9018e4412192cedf20d22244824825708da4c5c9f34003840a06fc727800311e502ee144910f106a20a405d400388da3fac44884b908ca00e412b9373037629a47cf90cd105e20ac179832510d2211c100862700e6000c22048f3815e228c475c039099a239e12b873891473c044488f24837f393c10288e7114601fc01c95d30b1617ec2648dd92bf2098c41381bf0e71228e1028e4f11ce574c2fd94610512228c232846d11d608bc8e548eb8bf6132484393752b363d9a473ce4f040a01fc47395d31c22518414488eb0c125edc6e748eb80d600e46ec95f904c620bc4078247090e1ce423296f691cf081472795d311ce182447597b71f7923aea308289215204dc8e548e7840a393c47394610512530445148e7840a574c03f88e691d315742b1838c91cf08f446ec1371775228e01c825714d21ce4451882e8bc315542f048b182f62a12451c48725951726303829a818f1ef42e4855f018e1b1c3c792c50ca646b2448c91308e2003400b8d328a571dcc1f441bb897209dc3a492e7274218e431d853d0a4e06ea114c0530209068623684250066014c2fd943d280e236446d80d90342) (ReplayFast.packedGroup 6 0x92c6848d66861b000c00a85bb061a45542898f24861b00ec0f48601061a434c797826d0c7d195e3d88d668b7707a42dd8eff219a43f41368c9d10a116ee186910286df4e243e48a7330690c363d8830c83d312f43d081832769005600a836f218e1f4c0f4436992721ab2186c30d188100560018015061a09f6754950b1d65005600a800306de0c3413e90cd22aa132c1b4803b06f2144c78e43798c0e1f0a1b4c6f321de16ec364427daa160de48a586010122162c8f2827d218a22347b9430d8fa629f43e48a732c4e1be41b4830d05d50de687a90bb10a246fc34c436f8fa60dba1b8c4d90cd60a7412a92a084fb09b4b9140158fa60dbc1bc800304fa0dc402080150cae360440c8d9086e309f4ac983711d0e1b2601c96d086f3431c0f4c1e904da3a6a00ac0150cae360200ac0af002a11b4c0243718d923a1a1b7c00306e229cc205837906dd195e4dd8e291d5206847504379881609dc1b8800306f10dc6001865706d229f41b845598ab23c6232bc0030cae1b4a3a4cf2b0bf63c8a219c60708661c7e96e84850e6d10ce017803b1bbe5c2c2198df286f30de4c2e92328de7181c30090ee8daf5b3c23146d3987e31043eb8c2e8d8f024486046578f9e1f2418886f90e89156e248989688b7156c22d45a9893a16a232ac49d31310e3e236838e8c9f08bc70d4327864e215a22dc4eb13c50046008845a8c7b1b6cbf54517897a145a316c5452e9d188e25e92288c3f224492b46158fa642da2f4c3170c3d17565f190488b9313647dd45b390ca442c26b8f068a973f640ba8e468a57391c0278f868a47485462c451d9a82348c3ec8d3e89f742347358889211d133e267907b04a239e2267c24f04b639aa22dc52302550ece0ca81f2825704ac2b4420180ca11e4910407f80fe08041d98daf20b511667f487fd1d950ffe0328479083a59ea1ebc4e52be10f2e8f698292ff21f9c62243b38c0a17f482c439197262e243f28b80871b31545c9437b8aaa4efa1bac3750bfa181c84d4375a142180484c437391da180cbb74371987a31043ea8c3e86df303c61e87dd18810da661f8c3d0fc6303a10dcc0318160d8c61941bf843606fa00ac015218d0496092802a86cb325463382c118f50d864208c7d19060d8c63f435fa03e0b86b5982e12ffa3042192c1eb2d8e07ca17fcbc505fe2f0a17cd21318be33ea15ec3db03ed0abe01d9712848309044778cbc84fb180430391408213152c084407f80fe44fa10dc21b06ca0d7a10dcbef06e22ffa100cfdf1c1d07a674d81e921d107767c88a7906c60dd45f741bb87b60f5c3664137a1aa39540ba9010821b1c9c9134015802a378a072cbf517aa0dec1b28c331632300a03fcfdf0c79005623690b8800740043c98ff700fe36f4001801519ea0392079d1d90ad6118a072c003002a024c260935301ca11b40dd40e58006005407985d501ca3f42079c003012613049a9801500fe039411e85990b3603cc232846d30da043409b40f3800600545448003002a01fc072823d01e649547e840f381e6000c049801500fe039411e84e50e12092c7e8822f03ba4a9cc56818103560304379901f178e051c5dd81f317821f5c3ed83410d2634020eed0131f7a180c1138a0281e7000c00a8feb2f4a092c0ee862701ca151c8d740e5812613049a984e50e1219b436b827929225e949148653313103160b382bc802b01fc3c980e51bf603940018015018a5f0c049807f0f2603cc100804b07663ef4157827d22323014847860d04350abe2328d3284fb18248939093045e086e1f5824d1405080688981850402563c7de42019f0e212c86e40f381ca000c00a827b018a01fc3c987f101e63ef462d84831fe6182460b40e580fe36f400a820101ca000a079c4c10cda024c27484ad0b3a03cc9734201a016000c06280152f86061403f82010436589400696d904fa421c780910500a6172213ec27d25fe22ec46d91e32fa63cc213ec0331d823d9ca808c228437000c00a80c5098219b404984e9095a16741d0827b2f1a194c382879d0f721a72100c033098219b404984e9095a16742c483a12f8609ec0c286d70fe24b9ca4886270f3a1c1432986c70bd253f422d800d08ca4c140b0820120ea41247ab8607057908063048c6d1fd5031603f8793018a37ec03f80c51c1201fc0018015018a0394be1809309824d4c2c4855104f606143368e112b2e236456e88b91bde369c94385310c4e4f7c2d941558266014c9b640c5840a000c00a80c501cb012cb1240c580060054062818500fe0394602958f21e211b48a084c909ee3e640aa906081cb000c00a958f0006005403f97c320de031413d823d01ca043466b824d210d0556099953881cb5f0c83780c5006609ec0c2846d01ca08bc1268cd681cb204c2988f66818b024c260935309ca5f0c13d866d0dae1d24973949131321e7432986430e0a012c28e80c508b2553a00ac015040902ae1468570802b01fc6de80e51122000c04984c10402005432b86d30a8e02ac07283a10abe086c17c81550f4e4b5438e8581055e064405441558006080400a80e50156195c369807f012613049a9854705f208f42af821b082619b42ce803302aa1a7c31392bd055a051cb26858108ca314493c871f04fa190ca7e805100f2072446d84fb0c0e43c426791ae85f300cc316846d2b7a))) (q (ReplayFast.packedGroup 6 0x16ac41f437d803a40021b4c4b92d2a6334c68433390c64e8411a429387d60a3c128862515c909f60b4803b0525080e25e87a104ee5be4b8d820280ff01fc617424fa7121f243af84ac83d3000c85841a18006394a05ec4e700d61ec4264860111ae08ccacc88d3051219245b194d308c502ee001901c802b02ec89b824f0176005400180bd034207a480b8333219a0f9c13e8b0f1c9909f680b8dbb04fa4332199c2bb1d0a2c3c1f08dec83d302ec7e780bb049e02f4a088ea88343563c0f48ead1ce20e146bf809104123a4205ec0bb002a1f4c00181a1219a0ccc1f3826701220da401d9511105e221416682c9044a0a241f684cb2f4627ec2328e11017a303c367808e866743347f4901706660df46dd433389960cca1f6d461223d0da6048959321fa436c33d862500d6139c23289312f210cce12d89fa849f02ec7ff80bb002a000c199836920123fa480b8607219a0f9c15d824f07f6286c7fa82091b750da605d90090006005405d833306d2181c8668e4d04aa3f3c13c8d3c86d3433404b830106d20f9c1338091013a20bc414888511b20b24144915519ee51848884369812e0c048668369202e132c01d842504b619ac04f89fb104e22541f690a10106381a1f6d70b06fb020c7e74369812e0c04866908521de020c3b98432866702ecac78ea9034302ec00181a11fd200ec128934d105e20a4442893711b24554265866b051e1d4cabb41a181761f4c0018fcf04ee102c1b481a10fbe095c1998d3c86d3095c693833384ee3f3a071c28f01c50c3626a837c85cf189449840bb81764002119c4e700d6180426a87b111be235cacc893711a619249308463091a1782104c4792ee102ee00a87d3000602ec3e496c9041102eea8580ba84131f3c53996270356156c5a341a1988229f4b1382e88177007434c40ab88da1eda00ec601185d005600a801d015602ec84d90cd0006142c89c40bb803a02ac05d958f1d3102ee00e80ab000644e400a909b1e2e560c87340ab803a005405580bb03421ec419987d30006563c86383e70412589c1198d5e8413355453e8d508343007400a8fca817702ac00e80150006427c78d84d701762c3cac78e05218e014c11783e704c2525205dc0031e36135c26091352b1e431c1f3826107da3e4cbcc8e0500a608bca4a40ab803a005405587b109aa02ec19980e38cd60da4c6140bb802a00747368ee90156144c84040ab8d32007600a8003003a02ac05d8b0f2b1e433407181a107ce082477f8d8f04fb0984236822f059a13c4a954209852a1d2c1fa888083433bb41b78dd681c743f48568f291c2a0366020846d2ca902ee055801d002a000c05d80d901c60fdc78e40e381b2000c00a801d015602ec14a82b317d103660018015003a02ac05d8375210a3bb4265809109f2424446d98dd1bae11b402992d9072d02ee87e90ad228a3ca430384cd012213e488f88db31ba072470a846d29c502ae00e8601099202ac06c8b0f2b1e02ec07181a107ce13e446f88852f0906861c28d8a81c71ec42648601052a13e446f89370cd61ab205dc01501763b1a06cc0ab01b2132430084f481b302ac00a80bb0cae3b9205dc015003a02ac264860109f2236443a958f0c4241ea055c4c90c02007400a800301562c3c7ea80d91e06364c020846d045e204cb5885290c4e1b1477c824d017503660018b0f1faa060407181a10c02082406c8dab1bca0bcc1f38d570a1a356a0d0c27b1012506c17340e3961e13246f98053045e1fb2055c01d002a000c7978fd509920244071958f0156432c86281a131ba3792071c4c92b1e42ec6b48570803b00747548015003a000c8aa80e32bf220bc40798c281c7421477685131ce1007600a80030c02132413e84f5002a39040018015003a09f43d884c90c020c3477284f901c62362186c039097a1f4c2dd863e84fb1324300830d0c0242c475981ed807207b200ec015000609f400e829b099610f47768e270ceb3c743038c5c887b10f4ac18e9f07ef0fdc67b443d80820dd491d8e70853742b475691450c963ca200ec6010992005413e829b087a195c62e8425003a389232bc425038a3baa21ec27d002a0a6c2648601087a13d61fb84f8887b09f4020801505361804212923b1cde071633581c485371324300800305360c367788c5d1c550a6e14d8003061a3acc020860103da02449389094861b0104300830d03da3a940d08d84861b429c0d08ddc8537000c14d84c90c0238ac790959b1d890a6e75980410c0207b485386751ed503662648601084a11b4029952f053603647b5427d802a000c379959309f22364414827d210a57e4742427d8de6000c00a827d2b2613e446f8937002a000c6b494a084fb422c7458f030c9643d200ac015098250449a891e704f2058413e8fe51ffe000c80284d51e823ff42c585fd11f509f600a84c10fa6000c13c8d0929621fc4186827d219a09545ec427d89821f4c00182791a124d440b091e72822180432b827c85db0bb4174823f8426464c11f427d8c0252c421e8d931e4209f4762443d899209e4a5884c10cf213d4706843d0b1623ea27ac4c9084a11b402984f501b23d2a186c30d1dfe433487e836f1bd90c36a858fee84fb11b44224015861a3a6c186800304fa00521b7c053078d09f625e87d306de09f2186c30d20011a66001913c8b77) (q (ReplayFast.packedGroup 6 0x54542789383012250cc711443389e2545402c803b147211849d9843288c302442304543aac64a1a278d13b09e23f9229dc633084635b2254c58b2336248cbc9424384863c3224dc4f10805023614a95f92396209c1129185011a01448d4446187f63b32042c14b008a11fc2a485930e664aec042810a885b024417dd3b3212501664418058852f1174ae4812482135e3c5a840ed85f6042202cc05931ba03b2088c58b06e103b6800878f00b213049aa81612f320444587812b1f9a3f247b38fcf01da3f1a088c78f09361e3c00188e520020164260935502fe2c3cbcc8111161e0a5c181c0911fe50a5e04882051d6e10947f142058b163fd20d1c0911e7d04460888091222d0446048842d21c103b62fd858b08ce524a059c4cd0221000614a866b04a21894bf78835000101663c7815900b24964a5980ed21663ad4001913f0122449cc63822501664582076c00301da21c4023847f0ece14a425c92d724b240040488ff31116446a076c47f02b2011c3b382350c7618e443184b9318e0194b4f84612b8215b424f87050f061a742d788068167132c62e967f0e91016602c82051d6a11e43c790b300065dc4001910522c2560c79840599c9e1e3c102815900b203b425e87952492189c05985290a76150c99f869d049620fc7e340eda10e400493887a9215101663c78205200211e40018059081e1e5c40388030e7e1d0c3d783d524e20c0cbb882b302c203b46b48be881db51fc417893701da4554265829681db51fc417893709920a5c80e40598f1e08140ac8059097a1e549248627016614a429d8543267e1a74125883f1fd502ce3ca84bd08f2170c2c3849d0952166439f95c10c361c1a02cc78f040a40040018209040a1e3c02c90f921e217ec6174059800600ec93887ed0996016486682672a22270c79291411f3e209c41582952b5a298c2989185108e02cc04cc00703fa03b202cc03b0896132c4e180992da220bc41385fb110a24dc8c290c91e3e46a49de8267052a016c02c81a30bb257fc35786ad1126186444786508fdb45548a598af1f511ece0488ff6885b447c08a8f8b085a43121d5d1130076446c2fd854b2da100a6131802886070c0c1d5451b8a3652fa221c17b08851996642809c8bcb15541f1c06511490f1626b85ff0b1648fc1e288f70cc662c21e2c19f0b1648fc0b688f71202461446998b110c24d94ae880b50bca19940ed805b0f660f141f147dd9dde4a5c85847d597da2d523e1c179029631da095c5e10086024c0ac98df08fe4c2cc098063261a04aa3dcc47102f64e4c026814f0a922a7c24884470b0e006494291d88f0f024473543a7881e5c0c02f817b018213b4140823b23a20bdcacf83a70f0e0f423dbc27116c11ea6851858b0bf647947b3479d829e05ec0f947938922127438a47918122424a3c7c0051fa11cd62369252800b001439a8fea8f0b119432496f48ef70d4c77d4773813a63fc7eb47659cb663fc81b47358e6a406a16ac60305a91d860488f0c8eaf19a476a401b8cc6006a3a9c77b1e0d0b5616a9576800300048d4474bb1ba100a3a3d42b1df51cd600284f08257161c09585848d93527c47e92fe87db10941f6929c8b7710941f694228a37201c1e787fe8257146c09543d781223f8a070c3d701c115463198bbc8947135c08644038122448a114c5fb0c06418a086c02f0451001680d80052002404c08684c924c6189c8f595811f7904368009013021a30bc04885fb22250436002804b272a04321ebcb2f0bba4ef2086c00507ae4004809847110fa189cba8892b11be565c08643d788120012086c2532ea2248c8e092ab1e3d00168008005021a08360488e92800b0014800901309923ef43018c5c821b128c0328473259a21b42dd98cd0ade0834b4a403781221d1a002d0132002128c01b8005296649640488e8f1842388a01bc03704ca0a0469e4037808e08040ac925908e6001426485fb19363a9c01b8311082a35243a1855d0b0e201c40287610af60432106c49108b905dea158e28806f528c21a820d24b2011c100822507ae3a943318c2b052a002416393ed1102174c44c400584d60704264840309f228cc46c8005006e20a40bb809c88074c04a599259012213242fd83531e110f5e23f806524b213942bd91c507ae157420187bf0d9e5fdc42f82830eae351c0dd85d91995128e8099001094655ec7de44a38e6a128c6c3822f0d91128e80087350122449c39a9001202613243a595f918ba20bc2a8892b094638fa3a5c26b0992477c017882f146624ac2fd823d045e453466c85411c7e0a1c92697c88e6b404c80087350a825434143826517b11cd639a823d0e9633e42fd8ea08e9708bc6c04735847a1cd46028bc08df308f45d546d38b16199c6948009302d1b3e55897f6881b13549dd840c8d9308f45e046c58dfa627234ccd0b0582349a32bc58b2799178625d96592d2a21b4c66421188fe4ad494f804b0126017c5ac930b233a52d4108851f31c916eeb2c8491008e11cc223886d3061153e331854e8ae3162c0b585ff29910d9e26b8352804b53ec1b3808c80230094008450d9e4a19a487c450b89e243e2204c47110fa553cb7a861b256d0ff620483fd07ad13c631997ce887b11c4a308e3f239e5bd2219cf2507f713341a943f7aeda41a21fac28117b10fb641e8cb687c3) (ReplayFast.packedGroup 6 0x4ac11a869123ae0832095c11300c600741be802924b211fc0ac80470dd6083404984bb10fa04ac1fa91d7074231e43de84151e25044e0318029003a044c11a869123ae3a6a089c0292cea3924031c029003a0df404b8062816702441fd406382b249640e3808500c6018454883b2805307b401482090052545411040298166024401481131ce663748494113822608860149086822700741be80290226090c83d950d0a52088412b8003192220fa121c22110a2000c41790af192207164959458822700a405981ed02260714110ceef0a2642c2089d07b0076044a0f6c0b300521e420e2c02901661e4400e82af06f9044e77790a3099a05d4b6893b30bf642a2059c0292139026e26480b280b30a3c79740299fd601645878e4f005200ec9a6882f101e630c80e4029844200a402c8b0f003a000c12282810076026c413918509ca000c0e28113276611e40f6828d22a65704a7886b50d6e1764686422180520884334820980060822110c221227a560c78c4221800644ec0e2c6332ea63472014c22100b2071400e837d161e090c014887084871e64207950d0f26060c02f8669271a07ccbed94fb0b361bda014c7b3005107161108059161e21c412193470cd2000c47281c52001090e01d802901223c34ac19633080605de0019124805300a40018176838b024401d86c704ae5bf404d8465102a20bcb70822510d25e5c7c340dd84d620fa02cc4a100b2007406e9461038a000c1ba41c58dd61adc3cf40dda0020f5c02c866900060dd480083031c9e0164334800306ea01643348003200200741be80dd268e024419440dda68e233c04884430755016602c80dd1d063bf40e2800121e90716800805901ba3bf42668e8300060d4c88040dd80b239148008059012203741218f031df6132c0e28ebb2b3617ec44d424381ba0164121429b81223dd4af990e28487000488140dda002016404880dd1df6071475d948510524ecc46c95971dfd071604892711df5037602c80032002037426691012d6a28cc2fd910108664ecc87c40dda0020164001910124e210ca02cc0591d42016406e8f1f2b06452a06ec05900063c7c01d963322910166121900100b203740018ce9053610949d98eb3038a3aa214dc0911c6a4e0c7e040dd803a1bac02c9001003a53dc1be820d08464ecc15782871cea34ec2fd8ea881333cbc06e8ec080b3400412180590006024404c8f0d1e5e3b049d980dd8996566c2fd8f24813303749d9803b2bf207b4413882b0bf6461442391551f3e46a4b3f8171269e14c404c40dd8122560c892405988460074375837d00b20abc06e40599cea0164a8893b3105e20a449588d92b2e433414d915287f70fec784424384860074221837c81bb100c13180dc87f70244285911684870fec80092710122000c10684cf0076090ca7a87608487011412180012dd90fee022900124de0fec022926f00b240021fdc0911d023a3c78483532229016604890c101222bbc0488e810a96083401d805907f62284b6885ab086e41e21fac089011e018c11d43e18f62038a1bec6f100061bba1bad34702b2007423c94612a6e5bd4446808f28e651e42ae85630dde1d0c37d8b7682ef05dc89d42af80ca11e48e28563083a2a442ae84e523b215ec0ac8ab102ba1d0c11d808e853718ccbe3417789e2443206ec633185a18cc1f0907880b305d4a88882d237a0abc06e954a803b131c92c84c702ee0fd425c96950c7218eca5185e1053601641be8003276651bc00e80b306ea39c4850959b1ec90a6e263925906fa131c0bb83f500060164a5185e1008e4ecc100801d01660a6c1128ea923960a5433a437d87ea01649d9837c898f0fd40bb8059276600521fac3f50f223f2c1fac3f52966131a1fac17707ea000c28643f587ea131ca598f1887eb02b40bb800305660fd21bec37d226d131e0bb800300b200549a384c70a1b02441598be9051a0a3c788450b84c65c44232808c898f05dc02c8015268e000c1598ecf07eb401414a8be880531d4c874910d005244f20bbc17707ea42ba0bbc177260205dc92c80590a160fd40bb850d1536131a286c0590a160fd40bb94b301223a54787864b2229142e1fa900289e3481478c43f582ee18ac0bb925902ee4c0427883f50f0e05dca59805909e20fd4138803901223b9c31a908e89e30fd484e449b899a132471343f584ca0fd20bbc49b215e126c84384f100b2126c0bb8b0f31ba142cad1824b0a1a423c02089fe8a1b568c12598dd00b21dbc503977c8a172c3c3e9907b0f5a1dc429d44c78fa61eb48688091169630fa24dc49b09e21d2c0bb449b80b213c40bb849b0a162c3c2638aed268e11942868a2311b2273c87884f38ede5e4a263d8dd161e3bf477d86070ede131c297853709e514bec6e852f1df5142e58798dd012202b486c86070e8d126ec6e849a82ef05dc85781771f8e05dc73984f10e4600ec02c809121264ecc854860104be18fa1fdd5492dad05de0bb84f100b20fec744809121be4ecc28590fa87f705dc1fd8eb08a1713243008c5c87f713c40bb80590226100c9d98263007618fc300915282ef0fec0bb8e8687f713c40bb805907f6024486e93b30b264edc285802d1471164e77f803914710fee1fd84f08867133405680910ef505de219951509e201642c993b31d5218040bb45938866)))) (q (q (ReplayFast.packedGroup 6 0x1ecc04c804d045213bc067832908e254dc2aa966108962aa40cc824725f63984abb88b3055908a619496610d46168c90a83631ca20ecc114860920d50ece01784cb2da10d8e23895370ac65bd4b3084e7012a10a4554432988e254dc2aa96f50c925984273806b0d46168cb8a970f28c22aa4189828903320c0419497df126224cc4148907055a26740b0927b1d510ca65548199015a39443b6927b091a209c46983290aad0c06a3084e7012a51dc35f8414809b152414c84712dea1a8c02684472a6e158cb3083c085335c540ad88b084430d8c453409989de0a640678aa903323ef423896f52cc201ac35185a32e2a5c3ca3083b308220d441808221219a065404c43b3ab2e237c46b893711a605242aa82ac85331a8c14c83c71552066421583b2891b236446b882911a649ec1568eaa87673ac47d383b320e110ae23895370ac65bd4b3084e7012a168c214c1b9062e196431b841597da4caa1fbc5fb07ed0f1e23895370ac65bd4b3086a3009a152422383c18c360f040dc83170cb10f0623896f50d4601342a484470c3651dc5b143b38c1204ccc3b4363863604a423186590c6e1f1214cc06b0d46168caac97152e1e51842088351051211c4b7a822113860654991809921aa43341198cf6844311c40268549239e111a04ccb8116fe0d741b1873c80df3b543d980990d4601bc13a85f902c211c443e954f0a5261cc80980a588e20ecc489406f8f660264265806f082a0882037c04b09761a8c052816108e201bcaa7852930e60dbc866422180a60f1c81e4099813208843d9406f88e2138c489855f255e003403791cd0cb2111437f8495146217c40d787cb1422051c551422188e2112c11082478cc6132c017825f288229dc322882f104e20a43ba876b125624dc40788d909f2565c2d2842b0852091cb5b88ab119a0a644b6888f07821944354409981321eca230c4b90c3d02662388099044338a433584cb04420a7441d9185126e235c35595970c924abc75440998d46406c25c9373193e026430f8f248133173c04c4415882a5792221d64b082b235c1bed185044102c61be80b083db5bd403580950976012caa780a5272207b455443e98ede0fa2207c00308050df60ba901c865313242fd858b10a50ab626485fb2d4905d6ae987b282570244ae984ef06f902c67f58ed5203a103c19480b1005e13bc001809102561b6c20b9123055a11c48a997f70ed232ac0b881751f4e1ee4868412b805e13bc001915f0c0e48ea058c329081e014c26684150886510c4139185221e02c414481990e9e024488d86670255110e20a802f012210ce89382710c691056238802f082a1b6c20b97f70ed2510c417892b240110561388635203d0ca61948e4e8787181c3b7871e855b11c420e84e50abe4abc1568653028e0f0cb2643a789de0e9a207d01d06523b547278fbd005e014c266941702d6209c9b08737230a443c1448199203e1d3c42143fb91b2273ca2c43f18ffa41a2194c32925fa0fc404885a320420fd47fc43f18096569c25d91e725fa02441fd8ffb1e963f843bb92c907e10fee7fb85a307eb12ec049847110fa553c362872b256e0eac3ea43d588e2244c43e83b3a55e01bc8e643ab88e2553c43e84bb01264abc1d0985a86530ca4277901d074f000c80d437d8006448a1bacf1100063c3a199c4ef000641c2194cfbd012212ec1948ff727263d1a194c0911fee04cc01886091daa014caa1936d08ca21f4aa78679203a404c95b8653255d0abe7f1965d1fd1090e273806b0ac6157c453423584f213049d280a900920642110c053053a543a100c003220104ae2fd858b134a605a059d5d321b902360ab89d7277902163198423174501fe1be807e80c71ddc01bc633279200dc45f848d152d00dea4e93c8804b13ac02f809509824f0457a93550c2e0ac4697920f043203c200ec02924b200740148063276602341108a9b0419007601b802908e601940428063003a0df42078047040202cc001879731a208d401286912d3e0ca41d440b3803a0df403182af0dd500de01b8085011a088401480631536011c23f87670a5202447488e8f0a5661ca01bc2210052018c54d808d0f0e00a4a59808d0442018c54d803701223a447118c211d2902360149259003a090c375837d00c600a4059812b003a0df403182430dd61e5c01484b9081e011c046806508e66344b4a80250d2218e41ba408d8256023400e82430dd6088401480631536011c23f87670a52024427d408d8052496400e837d00c6090c3758797005212e420780470756007412186eb06fa00a4031808d01671e5c207804702b211fc19987bb10021d0c1fa408d8442090c01488e529660244023815908fe02cc62e85fb223e0234785412b80520074095824380c600741be82af0486424c048822084870884048800304c600741be802900c62a6c023824300be13b41d3828123a22b142958b7b0512078456c91c884870884001809122461184110c01d06fa018c12186eb0f2e00a425c8221081e011c88683ab80ca11ccc689373004a5a54348863927660dd610083a922d20ca61ea8b3f3021090e00e837d0442018c157910c844300a40318a9b1d3600a4a598559213908268cd8827141d07b628f802a82574ddc3754085810a00a2089c83d3089018e014804724de007401480630226) (q (ReplayFast.packedGroup 6 0x3e41ed41278386139c0498049024d03e621e82db280203e47d041bf801e02cc09b81750486070c0df82ef01220814894911f2b7e4d440b0829885df0244102846d01f656fc9a881611fea0a66048846d0bf6524c79f40fb812203ec88e41bf826e02cc00781750486070c23681bf22ba56fc14c88d911720fd20dfc0b3026e51841449715082201acb87800f02ea090c0e1846d09960bbc13c95bf0fe20d441109627037e433486a8233287906fe01a846d037e49e418287290796086c2fd94810a623e92177c1752035090e04891130486070c8a4809989820262121c0911fe6403ca3082892e2a1044035970f09ce070cb84809308da109480684c10cd60884b13952b11b2237c44c89370b121aac25686490cde19c436b8741079640420e1c09108da070ca13824305de08d47fc42ef9f7a0b6c04881171e7d090ea3082a10386509c275824304ea045c1be978d239a18dca3b870307b61304ac2869f267a0e8c16b8fbd0c120bba1edcfad109641da1bec46d28c20a2427584cb2f1a1924a9588df126e0df2121c2352035070e048911322965184150828909d6024c21284cb22921304bc6866b0c9218dc44b84ac82eb04dc0ba81c2845713bc115412780d62aa412188a708c6190409343a78c660e3a0e1c3a7016604dc00783db0386045c23688d108865efca30444381223ef416d8f8a838711b446881c287b7003c65a914a874f04dc007846d084a509c80590bf11a2405a09bced5026e0f6c1d3443d9eb214d483543db87b6003a215d2ff1e8d0de6266803511721cd209bced5203a003c0598379026e11b42218fbc826f11b41ed813722ba56fcc2b83f5a5fe3ea21edc46d30ae46e21bcc00f1e3e452c09bc053228502ce00780b31c9e11b40ba80ae81670c3c059800f1c9e402c80d813720390a66a1e9154826f04dc23684cb28323ef209bc035099611b42128137284e0a6446c882911726154a3f4299812250f488d4137899611b498b803500d65564b8a970f044204dca40852905323d1a09bc4cb006a11b409b8cf7017a0de48664137826e51fc41488d9287a455a1c3c25725da54421bec66b0d55088618983150e86088215cd88305710c3e007846d31e902ce007864d08da2344759400f9fa2003c6de404d8c061eda007c7b3001e01340598fea838b13bc00191488167012c9ca84ef00060fd2026c00f009a02cc1eb92fd0806475c1258303012259442329263224a189cc0040cf860a153422640b3801e02cc049804d00d6139ca308aa90542033c87884bf295645b40e2830f0712229c18a811d05fa3ed47eb8b6d1ef50c3ea088fec838b02cc007804d019e43c40e2824302923fba0e2c4e728c20a84035938d2e2a0604208814703e502ce3d9800f009a02cc7f540fd897e024c271855f0b2e0c3caeb84ad151a0f6c62781b5063618da059c04b272a071478f804b272a014c05980fc838b012c9ca8ed108e221f4313804b272a475c125900f26be0df4491415d80923bca07ed2fd229d02ce8eb824b072d003e07e809102ba02cc007415d809a03f400787b302ba0aa45b184712a6e158cb3081b9062213b403591d909de000c80585411c7e49a40af92850b0d057604884ef0006574c2159112801f3fac727809101fa0134007815d038a3ef4786809109de000c891838704be02445348827197e446a1c3c4cd0122165c574816124f65884414819911b222d41679126838b05740078e3f300e189c76a81c504ae13bc0018a69104e461483893a722a5071612f8a69038a20ba0aec00f1e3e13bc00188e3099a29a4413918524120664b3482891052236483093a7059e1cb2007d00b0f6613bc00184e508e238fc9ca841d17e2003400791d9238a194c942856327160e1c29f8ab702b652a40f384a73096057435a83cb203d10ae923800d018212dc2a0952913aa10ac25386732716170a215d46d236e12dc15484ed012a519c92f86d10db616a220ac4bd09ce1052214c1831339105604a8597064612b4337855f145a554c3f940fd81fa3faa07fc6f5220d03f63d980ff009a03f21e3c4c9202d0aae265979481fb10f407e4149aa6e1194c0e814881fb0f1c07e42218dc20aaa07ed461051259847508221229e03f48c88a68878f452c750802f28c20a24a20882f105224dc46c97df0f0a54aa07fc0ff0ec202441068c9f22490dbe13694f4853f097c53b40ff809a03fcc03829f08c2452214fc36f300e3c7a118c231053d0dbec03836f243a452a1e0c17b05090dbec038ea081ff1ecc02680ff06de393c71f83c11e5e189c13888ca8783487480e436f9e3e3a8412f8a69104e4614b34829d229503fe1b78415229212dc07f8541272a11c471f800d1d620f1c0b083c0878f1e34933986681ff10548a481830a824e542388e3f078e03fa20ac3e91d423c7c64f914a86df406c1f490c91e3e0dbc8a543e98a824e542388e3f0a4e18e431d8541097251149d043c7a4ce0034c33980e878b1ff4b2443c1a0e2454cc5c8f2c876702f41114363a97a118a03fc6eb0f1e1f4c03f432988e25dc2180c003215d091e375878e809b01347e8422982da0fa41e2404d809a36f2110c301194107b601c923a816319ac659406f8cc60a7412c92a100124b02026cfeb01621ecc037804d019f11c40f640999552139c0358095044101367f580b100de) (ReplayFast.packedGroup 6 0x8bc01992c910d50016006895a800302440008dfb0122000489184ef00060244000912500160e140074001834200140df8001151205d2000c00502ca06fc1f48000837f059400281bf1c1213bc001800b001e070c6c9864f1c2a1fec43741c38016003c12696892b2e38420dfc46109c613bc001800b001e36346f984cd049a40ac1cb96890c920144969952a8003002c00784ef000636346bb80011be505960b281a1800a38620b2c16509de000c0d0800502eb002c6f74165800a386427780030016003c0e184ef0006002c0078d771be602961738164800b05d4102804b272a05d4102820b037e002c0078f2d099a00141d59489230a235c8a4959722a50016005800f02ea06fc10582051e5a11c443e82bb09de0acc37580a5000a0a348a4915322ba2a1c2c5830c840b002c00781bf04163cb42669489040a20d2105c00b001e0aec0df84ef00060acc117823d175a01661468058837f06fc0ba8409037e002c0eb800e840b3ac4414933083af0aec1228281045e1be20d0c04b0341070e15d8328837f002c00782bb02ea13bc0018328834311c49b9806b09ce025414b41658996059433d417580164404005800f09de000c1df41038bf6297a06cc5fb2add002e6de800b01b2040c277800b05761d5a0b2c4652d825bd20a4c6490d86237a09bd1a90d8620ea081c1031b7904d6baa81d6825706147d44103820613bc05d412789de0682081c00b08da14b207dc00322a9039612a936e81b7067c79e959481330ed445a86db0f7a159c2b281b52bd60262051d1ef254502661e6880281034eac453405581fa3f22005cfd1001e11b421a84ef0132002c02a84bf0102028c001827928223ef404880ab017a16f42418c16817b036c1db40ab8dc21e54afb869d2e36170c30e87588147003c04c800b00aa0204048846d04563fe2040c4bf012a574c03584e728c22aa49c682a1014609e4a0880a9010206e40949165239a1afc9b184ac8147518414495d308da028c4399020814752ac8b684e700d64e3455480a3038202040dc831505fa04a41a894610292434405582d12ec61a2a055d0d12ec60392051d4610542139c035938d1f7a0604a8e814705a207ca040d461054201ac25f8095071101560058099001e00d423684ef00aa000c0518081012202ac47280bd0b7a54bc46c8829117210e421d85290c4e0834a3f816102d223c47ec40bd81221b8407d8e91071e189cad840ab8102028c2778003017a040c0938381078e13bc001846d015654bc12588d9159620a43d0947f02d23f82093c46d024e0ecc13e8223219a236413b93f6824f00d4236812711b210fa093c829117251fc21c843b02c205a4294862711e2435205ec081014613bc0018127017a3aca064c165101502f6277800325ea0324a978ea9017a3ad2093c0a3010256c4313838f1d51020605184ef000611b421a80811c9e02440598483024e44b488f8601182d049e23684ef0006239405984f713f623641258829159651fc3d0878914e60d5c60f8c0106d65a6c86640f9854a51aa040c0a309de000c040812720e613bc00180a30102040c093803508da132c83a952b11b202f4b7e824b04b603e4565412788da5c54208815b03e60584a3f882911b2049c1e384f6824f51fc41488d92a55040e37080fb88da0cc2040c0a308da03ec277800328c20a247598ea90102395207dc4ef1cc601ac00197152e1e0882051c4bd09de000c04a846d0b2e13ac25680a3259e036e28b836c81470834277800308290206119952a80ab406c288800e80170264007830f0146002c02a808104f2507c2368f252ca6236446d881f1172072409a8ec102664d6400380e71d910206a088ede80ab002c051830f0132003c23684350102015413a810301b501560078099061e028c005941f010210d407d813300aa040e83e838e80ab3c9c65a805481f73b0c1d38ebe810311b4040824b04ea04ac76b846d2b5e10c409340db82063c9a040d51d1dbd002e051830f0132003c2368053001609e4a0f80db31923d14029846d319209e401a81332a86020430686272bee406206dd4111f79002e051800f0016014c23698c92025002e051830f0132003c0df82750016133401a846d086a05d490488351172175421d400b84ea014c25f803508da10940c091e706f203ec21c85290b8e1da409b91b921a20bcc39e80db001504de25f846d23ce09d409b41bf81320c3ca8e8fbc82eb1ff47d98b7520d504de1f78f4882573b845ba8eda8147028c0078099061e04ac25f8093026e02440ba81bf0ec105d607e8f10826f04ac35180fd0ec1028e0078099061e04dc13c941f09de000c09580fd1f7a068c09980a2826f003c04c830f026e04ac25f809302ea1ecc0dfc59714621af42b095d682eb024409580fd1ff504de65a86a3012204ac07e8ff8825712fc236941129560604c5b80a916ba14a412587692afa22fc45c892b01f6042409397891dad042625f818116ba62dc3938597012613a435981090e19049e2178f3281f700d4266873481f31e8486640b38dc20cc202ac46d0c6646e412c8873255222fc8d7820b00aa203c1184099826e05d40958175012202cc09b800f08da13bc0e18243037e02647de88e505b6500446b80f9274a012422191ef1f0903e604880fb225102660e180990486070c23682ab024e))) (q (ReplayFast.packedGroup 6 0x452c7d480d92b3500e604884ef02ee00da014c047007202cc01481ed020605b487740298072011c27780010052024426693b302ea4364205879d053502ce02384ef000200a426680ad1902496c0cc816126c2369402894ed08ca2be40ac92a4802b011c277800100520244056803700065a748fd80ff02f202cc057912521a63ea48b08465276609b417980150c1e4a9416e8bc88167011c2778001005200dc00180b302ba4ecc08a41798a2603fe02384ef000200a401c969d012200dc00180b121c242ec9d9826d21fa057407f4175808e13bc000802901224ecc0d490b508ca0dba0b2c037296208320acc001008e13bc014823702b200dca5880030dc2496c15c846b0329057602384ef000200a401b80030dc2492420b8c81146e5a120a6cfbd006e000402384ef253600a201bc0372035052e0238fee818f058c6d24037806e465c0ba40c5833e39ea01bc16502ea393c01b84ef0002545431980c5038613bc000801d20624a5476f40c5806e13bc000951521524a547924037829600042779515008e108c319814d02ba00dc06281790342045c0638ef6834305e40638ec082f340f408b8f56818b3ef430181790b1603120bcc00100e21714063c19f034100de00084ef2a2a052c0238423029a0574021807102f2068c06381b71f7a071c2e2888d006d071e023819f0109068e7ab8f9904523b020bcc35b0c66000406a81c505e60c0c5fb84790c1d05760008043079245b47a38fdd0c6600041798fbd0a4a11943078bf6829b052c834800109de54547928047036e210c042414ba026132400080432b4e2c3c319814d2192162c0d18f710f8605e40ae84650296092c112977a834710942c69286829b000402195a7029a1f0c2328b74829b0004021926f029a07140d1414d80022c3c0a641c584de14c40b98062829b5c145ba414b8002052c9058019029a4cea0e1c3fb2b2906fe0b28ea8834306dc5d14175808e3faa0b6c0470de617ec87b416580024ecc3d940378c6600041ad877704de05b401b8acf0a5214c423284671f0e054c95d808f230230ea0a2c3d910f1038615385e90c79036e1328e6681a310b4000404d87ae011e02680db01c206840b28046809b13bc0268003028a034480a416589925c9a023c04701a213bc0df40db8002036ca5181c281b7024406d414580024ecc277804d00060244068912281b703440ba804d0d4613bc06d837481a3036c00081c309de011c00e8fbd028a03440b241c38002011c106821101223c340bac0db02e906fe180804c82eb05d4277840f009905d606d8165028a114c07041458122011c84940e189de0004023801d1f79036e026800110da011e277804d0006000404180471e5a00040a2806508e601348e2855509ca036c070804709de000c0ba816b277e06fa0bac04d02ea011c19941bfa766454a0bac0012602051602684ef0006011c20140e18002496402381c50099011e07080db000213bc041804d0006097c0a2925926023c7c76f80390cce510c0b583c3105e3cc44078046828b0004041876101c306fc06d800109de013400180e108e6019427291c52602155401c8271288618d4417880f0cce011c83a816b277e4f62023c47300ca4714272804702e903860df80db04ae05140708fbc828b036c277804d0006024412b81bf000200e433397ef08660a24949822527f6189c23f86db008e051472592770f7e124436641bf8386036c266800109de0134001804702ca11cc03284e5238a496483082712886199c4178829101e2364167914d02eb1b6c0ba81be838700049808164837f392c7e241a18002496480541758f7e158c0ba41658122000492c911281b713bc026800302ca081c06d8eb082eb2b341ff40db809a00040b28207010605d403293b307c6071c24d855501b6398c7148ea9033e242c2c582ad00125eea06dc165040e036c750417582ca081c106416582ca036c0008d7909de01340018eb10002059406d80831cfa3a84000820d2766398c71482291d510596000804724de1eca06dd2590001013600092590099026e04d862081a309ac070409b90ce0eea026c04d0f6501fe2029846809b01341b48000809b0594068807f0136013406d80b12295036e00080831e3d026e0268001037e3a82026c16501a2013406d809b20e60004041817531a214a40d08f2904ae15c20d0d6f322a905d60b5806508e63ccc8ac96f30a525964248837b08b9026e06d80010106034404d80b11dbd026e06d80010106059404d80390b71036e00081bf01a2398c0b28001037e0344041804d1d6238a4000847331a214a49ba8ea9242a4e7a068d301000101360b28175000206fc06880db228a3a94790804d20c9036e068906101b603440b282712282180c0d040db81a200040df816502ea3a7c72f80db1c4903460689073038600040df8eb281a300040df81650cf203440e183f7233e06820e1c25f01c106fe239887d319a553a068c16502ea06fc33c81c3034217ec97d8edd01a24a5a0e1c24b23ae467a0dfc60904b2068600096730c4e4b34032847325610386b00882911b2182427c8485090e038203fc4ef00fd05d6a51800082cb4ecc00040e18002011cb00816b29a9003e3d88246800300046de400ba30a0382000c1650016003c000867903ad05960488ff700163fac005800f0002) (q (ReplayFast.packedGroup 6 0x5d12122c4772d0507d60a4812703d3465c032c0651b7a5574743955d1c7611dcb5093b301963aa473184e506ee3a82032c0fb0292108c0324125848a07a2032c12708f210742bd81f50c6626a41f180650166010c09243bb88ea555400b84b1113a575c2cb868287734abc69b9188876b02d473143b391fa4ec21bbd65b25450d861b0873b06ed0eae3b1841309590e9e04984bf0d650e8e2698427112a198459b429f8cce0a7a1c7c38f1ee9044e0898500872f4814859438fa40a3d72194c32921050e269028f66870305eca45410f8db2137c3de810e86fb097c72d437baaba414a1bccdcd09ae0d4c6e24375a0e2414c902903086e71b8cbc0436f84f25af21b6c73109590dae1608bba833b05ac0ce42c585760b121b4c41f14b622d21abc63321f102d6146819f09ae02d4b37883486a304fc72a4333a40a3f8a198c8f90fed0b1614182c517990ca690290d8864b0c1488d430f9442379a182d2051d5106860df81a1051a2e12178c25305e10c0e2c780d6836b536c089c4970db21ef449f97e9139903861f5876f2e91026627483b5116a04a40da81bb01c212ac24b8098821f043caa384a71192044c2fb419d93a2027202dc663052a13641f2826903be4134b01888110fe067c0ce89cf230a23d4340981f26be46a4bb38b2f0c52016cb118ad70ca1002e47a800a818b45b40624301833e199217dd339060a1cbc22442efa6d64822173c6330cf90b6e00e81c685ab259c19242d182fe09d4b5e42cf845e2eb2005c4d9001501be26c806e804b52c401240ef8fa603ba031c26f00c50b1615d8e748573129c32a42b78b3a116a00fc3132e31004600f801084db09b438542b59992000a156d18d00050aae36a8002854f00fcbcb40ef8d4603ba152c05d00a6367a150ca730f921d7c2e1424389b2090a14dc29d2f810a66057814883d31ff40f44297845e20ca13ec149232e049a13bc273013d09b6259800284b70f9413082c484af00cc029822f263109160cf80e684870a748d38d3884671b7c9204231833e3932115c2550b9100de01b85f2800300043bf422980022c6a112c0012e49088e00090c68443000474e4211800235ea106c0011cb9082e0008610840f000484f420580023a5a0fcc001226507b60008e9883d3000482d41cb800238020e3c0011bd1070e00090ea837f000486b41a9800243920d1c00121cd068600090ec832b0004821417980023dda0bbc0011f2505d60008f8e82db00046d0416580023e520aec0011ea505660008f60829b000489a414b800240020a4c0011fc904ae0008f40824f0004801411580024012081c0011ff903fe000909c81f7000470140e7800244da06fc00120b90366000910a81af000488640d180023a32063c001221103160008dfe817700046e440b380023a6a052c0011e3102460008f14809b138c2cb84ac808f1b948f84037856a17c2003c6df2fb612749204001800213bc05d80368003000405980c5014a1eca000c0b3008e00ec062809109de000415d801d0996001c76f8f0d111a4ecc76082b71e49011e06280b3000e011c78080a5009903160008515000e3b52059c00101660314bae87b2818b031427780010166020c00e84cb1cc6024474993b308f23aa4b7a81492b29031600080b301060314bae8790818b000406b80b38166031401b80010576001c2778003018e4ecc792959511b221d41dc40c78122001c78640c589de000415d801d000e3b7a059c037000e000405994b11ddd02ce0038e28815705ac7f340398dc2502a00ac2f30c1e2f82003c015099a02cc00380ab0072037c0628c5d018d031600a8007015600e406f84cd09de00dc00180d9018a034427c88d911ae238456e886101ce03ec0cf973f2b4204ac27780370006434a07dc4ef01f600da073d185099a13bc01b800301ce451206fc4ef006e000c30486032289036627780370006052a055c007002a00e405580d8818f13bc04884cd006e000c0009095215a22340cf9595018e3daa06cc039000e005426680c501a2036427c88df11ae22148c280df01cf067cbff40df800200dc0219837219a0a34afd40d989de00dc00181f881a3001c00a84cd09de00dc0018ead033e56549f488d6818b001c05984ef03d200da01cc00700024ecc01c4007800e005426680c505aa0344bb684f481a3031426684f500024ecc00380150c120c0a062c015000e02cc0e084cd09de03441b984f911ae461406280b301a23f3a003c0b1002a133401b800101b20a5416a80ff008660dc08190cd07ca0984afd9603110221fc442881f230a237c8d484f9000e072c07380de820700dc00080ff008660dc00a80d901224ecc9e390c100024ecc14a8091099a0f9413095fb2c06220443f8885103e461446f91a909f2001c0e580e71f0d03fe00a80d905aa06fa06cc0370166005404880011ce6010cc1b907b01fe3f3caca80d911b103fe17d800081b321d431040b381b202cc000801501fe4ecc055c4ef006e000c055915481ff02cc01c40d98166000401b94b1024d02ce0588001006e52c400a84cd016613e446b918501b24ecc00a80c51d5103660b280008167000401b94b10c0608349d98ea88157180c0f64029897a02aa00ac14d002a00dc2778003016241ca00ac4ef00020534266803700060054014803b016602c401c93b3111a) (ReplayFast.packedGroup 6 0x34605a82711b0102d606881170376373c0dd8dbf037600840f680b51c2107b61de8db0837712d401083bd09025544ad994db2c0a02b401081b7096a609c1de8fbd044e210c5ce411781a2045c0dd8d831afe35cc05a8d74837706ec1e18e65076a39820ddce511d5202d4720411781a2360436e84df004212040a9965f011e293424b82370472018418e94f7084606ec73182311745034611680d1022e049c0f68fbc841b199c129828d254107b607380b501fd045e07d8021111a3ef409380e70042045c11180d70206199cba140d1845a084410281ed0b16135c1068221084a4f140cf84d7106a24142c78c630bca0342116c02122da02b40108317036e137c19792410db208b46bf8d731b0e1ff43028ba0845b02b40db8545090201140a99541109e546c085841f045a5aec7de8231044e0cb2197c3170dba0ca6c308d70862f00848b680b284e3000c24082ac836b634c32d831703ed008615a802080cb13a40da83cb094e0192010c0211fd5085e87793a720890086010901a833711a4891402180423d1a084c3b3087100868cb802081c3414c9d8912680db11d42af83b88043052c10b802100da042407089c11c9d038627480e125fe22fc4958271096a606c4a08fd1033613cc893427189d2066c749410982120eec4e08ea082130384727981b2d1a042485140e188ca11a46668e9280db085c0a584e9004201c4056827101c211d42af92af00da12548c4406d88ea55540368017255e194c2af983307421ad435885f50bae2a34382815f0afe1c842c240e181c249b4274819b20a50386298846508d2414c749813302ce12d4c0d94db21260384893427184e20eec80542718b9e1a8c7fb80f71f79066e23492ff116e230ca52855509a6014c2128667299d03de23484d3006a04cc2ca940f103a206c0cd88b9230a230c21d8439231e529466e862901ed085e10b8f9f042e052c010919704e2014c6948f6684e31b7426f8507096a38ea10bc2172025038630580e0842f465c0a58217004209c419783290a6212d426b84df006a0ccc4a3850308ca4bfc36488bd117246f49ab90d502fe494a199c0531a520554818432f8652014c69490a2865312d4c0142718296008410b8ea104e2014c6948e7284e31b742c584d7084a1424232858d25fd091626f86dd015e1194ab942178296137c010821716561194b46421798d2052a09fc4df248100860108def004204fc70c4163815a1b740b180ae83d30cbcc6041e5a566385a09fd19703d2079409f802109be376410b828d10e5085e25a8af083d300846c041e5827e137c01086dd23e236020dac4df248a058e23283ca821312fc0c0810903ca0e9a09fc0fb004304fc010910080cb119459b402180ca04fc1388021013b085c0a4402183d205242408021013a41fc86c92b307d2438a04ec1c1004227f402e8245210e09ac04e8827230a06d419492b3072d008626f95732fc6008483f8f7521c609ac4d9882f110a0f6a010c4b1012e09142cb88af071e058c33281992bea1a0c1998020848b01749028f5d1a3642120f4c149048a12040e08e87096a5544ad998d92316536cb02813903d241fc871922b21b107a6ad9824b03825544b02816109a6109c0f48389210a48ac87f43898cce02d42c592f1216623dc86741e9a1de43dc0f4908284e304fc1e38148827f019409f814b04e20f1c1c48f8687c7135c0cf85ff0b1648648dd43898712485c7b443d384be4d021bdc0cb1ead09c60a5813f00ca09c41bd432f88ca0cba1bdc37b01960dd2138c065027e052c1bd83d3224626cc417888509020f8c13883e98db21422138c9b3105a46f40b1827122264acc8934271a11e09c485943e389025f8c12f912721260f6e14696a687a704fc032814b06f616dc0b189b3104e46142c7819900ba346c41691bd09020f4c1ed81b507c614c49d8921721650f8e90b90a28797137c1e5850087b7017468d8097064a42a21e5c495092e0f2a1e9c4df012e12c4ab983050b2e57d4341921700410c1618290a886f702b405784652d050cc6065907084e314c49d8413f80ca052c12283c704e204fc7d384b52aa256cc7cc848101966364a6d918b02723d9c7ab95b32aa2581491580b51f4904fe0a5806504e20f1c122813f229255440b084b50902032cc6c94db20e214c4857837b223a44ac0cf83312e7d0dee02e83d2827f052c0328271078e091409f83d7096a120406598d929b640c41bd842509a641a4a2f84a887af032c830413f87ae14c4ad9824b2aa2058425a848131b2536c1ed80b5027e455a1edd0b30ede4ec447f892b23fd0f5e94a90a284e33ac40658e63078e618436c8e9304e239ca1e6c7430b0d0f2e02e84d3230a230c2c7918f03320a2422a43c78dba61821e1c0cb1cad09c6146825329be0fac75a424589be2e0a0fac1b7010907a61f5852080cb01940fa8245078607a46f88d9d1bd609c4948882f101e0f1c9558dd2878f11d4b4141e9848a07a470c43c3ad0e07d2122c1f500ca0914b3b855508ee5a849d980cb2092139487c97b321e109160fa96770aaa11dc03284e5048a07a49d980cb078641c48a997b322910f0e7e980cb2766570c23b84e5096255ccbf186b11e923ef4027947f104e234cb3b8555012e098c1e1858909fa0a044218a148787405481184d7033e18142f14377833e))))) (q (q (q (ReplayFast.packedGroup 6 0x375a06cc0491baa0d9c70340af8296012403280231f7a02b4122847509ca02bc805979d202502be05682450dba1394212884d28fe209c6dc80ed1c210196011888d004101861fe86ce804f40c4b2d90a88047008c86e8049004601841559101004e481436e9086804f0524011cff700c2052c01182ab0dba032c80d80490d46044cc108026804701840a586d90dba0124057802303d2019415585b680cb25242348dcf1c3a37649598e088047012436e86d900ba00ec15586a301b2038401180652dba009c4138469230a04146e740d98dba137c15584b10a06119480d86a3004e3f42057c0610296012401080af0042012415586dd0db202b406c9217215e42cc01d90a30ede0a7a06cc4810a8a5f3418c97d724661c74546895e815f1b6405782ab0dba1b6402e84d30076036403295670046209c8c2858f07e20416959936522ad02be2408153008a1514beb960b109e0044085402789a600ec212826b2ace539c4068027104e1c5c31482911186549c2e6850f22c60e4c48c8a77112a1d344974061856a018203fc0ed0b95019602e84d32062428c08290a880c3019486e80610092019403f80af1be200bc3fc40af80924814030c06100ca421a03fd861015d0196030804900fe054403285b72245036e08b80db094901967fb84df012e044c49a8827230a230c032858f30420e8ca9385db0649044e3508dd8821b42ac8528ddb021a40ca03fc06100fe031e065801c80ff0124030807f015e031c7fb40ed91a64614978866107c5031e06380ed00ca209c0c6947e81db031c070c05d09a600ec06cd015031a1ff49b040c784be031ca888065104d031e01d802306ea01742698097020a0c12011d0a32282008c83040af80c2012406b8127240a03fa03fc13f0295018602480ad00fe437403080af018e137c28384970a121194010814f10aa02b4024807f024a37bc6578a68818f09f402440af80920184065827c80ff465c05784650a12552a030c04900c201fc04c8151018e0364413806521b9036606c904b1be2505c87940d9812e03643ad8dc706fa29a206cd8691bd5031e030807f0132054486e8049012e00842a283191cee0194413877280ff01840248021015a02bc03f809918b60364063911320a605ac232803b288220b48de8827230a097c6fd80530226038489384370ede182c94540d9815a02bc0b18469104e373ca5b8e08813361840a5407f815e11942a2824518b601140a997d70132213c95d810a80c30124076806100fe06ec26980d903d9049604b8e7681b301240dd904921f2012412f819f01561992063c19b1bf901fe05680af0076109403f817d0cce097ca20817b104e4bc488d407f80ba11a470c8dcf07a63842030c0ed0092025c010804502a6018403f84812b9e4aec11c8193267501fe111822500fe06540e181bf034609cc180407f844a04a4056803b015e552c139809f024a20b47de80d92dbe031a030c02102a60114076804902d21204ae78a4d257608e403082a300fe0ba412583ad0a5206240da8221015a11643324189812e263459d901a82d3052409480ad084a00ec057954b024a3ef406c80c702d6162c10441258076017407380df020a040a076c049015a03b40928169048a11647f180970b1e20d44148e770ee505a60568c5b0252088c05781950346071c0b487fd29ad049604b9861044604941148189038606fc139866483130494056803b015e552c13b8827230a0c0a076c049004202b40c480cd01da054426f82450dce55cc22c82b908ca192486e84d300ba25920a8c48318b6306a076c0cd03121514056815330c22e340a880ed00221d142c18465053108860558fbc83db412c87d90f3021a37c20ddd04121b643642518de6836b410486d96f321b105f60c6947f104e46146df83c508d244720bdd511104e46140bd83c507f105ee7038dcb23a637da094c0ad09a616ca08bc17d0a8a126206dc17b029e577c2a286e729ca033442785990b02161c09484750ad10126024814b06aa0082024c0491fd502d625a98268093012427480b500060aac2598506816b012405a80db022e01c4211823d1fa25cdc80d41178296043ec6c8dbc81b702d4024802101b602cc7318eb1015a01b47498117021d01b6274806c821f11a408781b4822f13a42a2924106321b641b4822705060b146908bcc81b73ac402480b50042108c05994f7022e26a427480d5015a165c2a292410962413c18c86d907560e8434187a506d2036c1438d1f0e3a1ca46928d191a7635146a1835d064d045e08b86d91cc606d675083511c81045e19480b2816b393c01083bd029501260108049016a45b433680030966137c04984ad030a0aac3f485a706da251c4e540b58092000c25982ab016a02b40db89473066398c00184b309be0aac336823112fa12b415c86491d52135c9d38837118e3374749404980923ef2068c0531a5240c2024ce4f016a404c80d93a7106a012408b8021036a4e9c41a84d701a2402a0dac4d7084a061cbb586e6822f01c40568125036e08f40008b96809300841de80490446039c1de8117024d01261de80490792039c09393a7106a135c21297870205045e9d38835006a18cc1a540d18b165f4205ac0b501a200848b6866d000612cc26f8093095a2fb44a3866d000612cc26f84ad05560ae415684750369) (q (ReplayFast.packedGroup 6 0x242ff858b0296043c0b380a32fe6041423294931bdd028e0f28009015e028c88241e58012059c0cf858b026e02bc26c814b02fa04a44828add10ea5cfc8678df12bfa56ca09bc14b02fa043c13c89c9029605f40878021001207042d180ad0dc60dbc13c94b105da0e7411a410f83ca052c7e880af026e08240be810f042e3fac01a8469052d085e26e84b50441043e0a5810f02f904de0be814b03ca636410b81371bf5085e0578fd1253a20ec49b8ff7029607940578fd109b2085a09bc14b015e3f4426c847502a255543248051026d089626e84b521c6088623d809c8413082480d4217ad820542104cfd10412480c0574209829605f408781e583ca404a100c6e92f0107b66ec908710923d9a074c13301d107a60c290cc83cb02b401082b3001217fc057829d17cd07660108fa8838b1174006846e83871fcc0b985f0837708bc12d419b852a333a0b9c59f0eba12b2088c7030cee175a023c4d9053500260048dbd02fa052c7de95e7008e002425a85a30376070c0ec81e505a204447cf90cd038a0bcc3bb90f9009611ec22282fb23ee2ff2088c17d02962704af380210b16066c0888fa903d23e1a088c17d029600844e0819b04de1ddc2c581c502e63fdc088910308f62a52088c02102fa052c4e08111033507a621383708337162c26b817d02960b4486990c10cc6109c0cd88d483cb05f40a589c1008e00840569093216242a421384d30cc6162c46a887b04b21f720ecc17d029627040238021224645748a990af084e162c0a5817d05a20dc486841c382fa052c4e080470042168c056958f0072424c83d90b12152044621381108073563c97e82790dc646cc97789c90e4a5b243d38039047e608a0ddc009057608bc01080ad047a0acc02c8bac82273e2c9ea8f7e82171b8ca5c40b7841e4a7204ec09300964b82004c0210296032c8398009013a0cc40a5409d82fa052c24080b70642027205bc17d0296136400480cb31b2557421a80b702fa41c483494b10b163adc81840b7884a109c820400982fa052c00484810c4e21f433c80cb0ba900260be814b01961204c6c955d004212d408581050a06131400480b720da195c81a40b7829605f4ad9824b0cc619fc82985df20d100260be814b2aa20584ad9824b084a122c21380090912410433f9051022640a41f9892312520a54294918511ea46f405b86ad0bb216d2085c17d029655440b095b3049641cc085842720a2497482b410b8cc641a4b228923021506d62aa94a4835f4e7494e419b90f634e20bdc66b053a4eb441a8875069d011e0a5817b0042032c0be8ccd138211940238dbd006a066c14b95e71f51066e0238ccd08ca36f401a92ff116e23048c28825253a193ca704047808e066c0d783731fa906be7ea82d11fc2018e298817300c640820cdcccd08ca579c7b582d12d523dcc84b8fac808f011c80d83731fa1011eaf38f470cc6136425a8ccd08ca5e0404984dd084a4bfc45b88c3112a16247fb95271fa2155402385f30be206bc388418d81623aca0c4c0b11d2505f60588e4e82f73facb45814a82d302c4059416380a60a54ae5415188ea4aba058c0b1015d053e35c8b6e80b302b402c838a827f12cc26e83230e0904ee82483eb22090436ae784810a8a5f5c2848d3724e60432094c58b295903863d0862c802f555400b80e0824f48b4a0a412589b24284859819f0bcd045e23a84db0966140a089c02120a9043625885c2821719f483a410589025fca076c02102290386957955530f6013206dc02122a903662128cb681a3008488140af80424072055c6e30a1101fe065814a80db476cbd64065ab52088a013c2c90ea2493a010c021004e052a024d2131a0a33f462687df19d5009e26f987e80474e9c41c8ae7033e135c302837705de04cc7b140219fd6008c010806d02950086011806508ea0ab480d901300423564011806508ea5a0c7e840218042009c032802308ea0ab4c318dbf00420124011802700ca01fcc318e1080ff618c23a9683015a036c03f8db1126a1b4c413407fb0c636e2032c049000609f2013c023004e0194036814880cb01240328027004601fc05580af08ea5a1c15680d121f6135c0f640d18092009c03f802300ca02ac057968708ea0ab406883e901b2411c84292b321fd0366024802700fe008c03280ab015e5a1c23a82ad01a2139426b979d06a6409a068d083042e3dbc87940ab838e374c6e384752d0e0ab41f48deb1be24acc6fa407f804e43e402480ab0046009c03f80af08ea1394bce90488157008c024802700fe02bc36e889d208a43bc0cf84d70156535a057c195034608049d3986f106901fe0248065004e008c272802101aa071c6e38ded08ea1b740cf889d1bd605ac2ff96f32f66596c42d88f703b607648e1832b0e2604ea013c065004601240a5847500da009c03f968709ca0ab48a980af09ae0434128828d12f102be6ed8e0b1ba2384c66396dc80ff0124011814b00da1b7444e807f0076402c3fa8827230a0f14809407f8046052c03680651b760124032802302961b7444e8db909ca3ef4212807e804f052c0118049015e036401380d120d1009e029847507d25a1c27280e1296e209c8c28105004d0386029825f2682450206cc14b004611d40328049015e0fa4b438379004611d4272804901b252dc413965b03ca) (ReplayFast.packedGroup 6 0x345c6d1401d8082001c319803900b20074a5593391819007600e8023008f044c0ac4029805202aa011c023024a3ce2011c01d000e00840048f9b1ec6480c6d1401d8012007402380cb00463d52023c0590b9e02b4587810a803b00e402c8047000e0084004815902ee05d400e810f02ba016c1114047825625bc240860e8073016401c80470192043c0928112825316240834125800e0994011801a8227001c0108177240605b2087c18b161e5544011815c81930aec26b800902ea03246d180c72b663d5412585208193032400340478072173c00480ad008e05d47b182d1021706dc3fe8b9c808f00e401080ad031652ac0ac8f6b2aa262346cc8f5d00a61094085824b05660a7402385c90ba6353a085c00729560564c468f5d031600847b583b10ed2583a01cc0391ee10396134800b800e60f4005887e8193014c1784039801200e40558f9880370164003802100363d6c06589c1311a044c6d5401b80b212fc26b80070cc6480cc4680c91b2e36740c08425311e006a064c059161e3ef2055c059000e173c33c80ad03b201bc58792591ea218cc0db87fd08463352037c059000e01bc0ae816d0302014c0f78199045501bec4696871b4e3e1c7bd846916e901660588e3a808300247cc403981ca0762014c1d92d0e3e1c0cf817a8047067c0e085cf015a06dc5ce4015894e19bc33886872fc9001e03780070382008c80d814b015602b400a8029029602ac80d802300de010467a80070382107c01c4041b11a12d43ca86df2f021424283849d0ab614e4b6485770a3500e60558023203633d4003814b096a0104113803880831e5436f85090a0e32a41244039815a01bc1598be500de016200ac0ab0296406c011806f19ea001c0e080ad2962120415985090dbe089c20f8040800f008c80d80ab029602b401c86a3002a5044ac780370302547400380c9021615e42848d370d26602a085d51d030251942e38693075d032616a81ea813b54740c086910d2a5cac8f84099ae661e243468623145a499a00ac0990046052c05680390d46005480d80ab206200a68b68cf5311a09e41b786e3236600a44e492ef05da1e6c2e08e69138a190c2c0870317f6553204cc039002a630c407883b253a373a037c2b5203500e601180ab0042005480d8fbd282208f405682b31faa370414682ce802b008c80d80ab029602b415a94b1161e4b6c8b682b3007240fc81a8f5b09020a3400a40398046052c0558b0f2aba56cc12598d920a64a5c407883b053a0fc4a7740238296002401c83d7004500e60e08021203602ac0a580ad00721b8c36f80232b66554496d96050566089c020c05917c9008e01180091c1100e6011800901323822011c0210072042c019800902ce008c23282e51f31008e0b381290072042c9d38839120e2b9c0cf85cf021e027480d80ab0296002409f818d008242cc03786050046032426d812502c241ec2aa81c4808300cc80d814b0dc60102037c00900dd06360a5901b0dbe1422037d08300de423a0b3c1290072042c0cf810f00a6406c055814b077a0614115907a827f173c25a8f631ef209e437197f3306634247ce81671f0504a601c810b274e20d443a98c3021d042e0878039203602ac0a58009027e042c117829504ae4a74099883b110a06ec09481e91f2d04a615d955b05960fac09482268217043c09f901b0156052c004818d09ba042c851418d8012402209fd01b02960024232940921465aa48a0409d8072406c0a580ab096a024c004804b031a027412b940902661194aa784450e5618e4c3e853d027e3e5a04ec14b0156406c97e84b50012428423d84dd01390636004814b0156406c97e8071180a00e402993a7106e07246128133031a61f47b1418d8072083c9d3403980e2406c055814b001202b40c681e5004200e415990a7051a08f416741e580120084832418d801201c405b90610d46406c055814b001202b401c90a28313061c373417b80ba08aa055c0b101563ac20b3c7b108d2307a08bc009022d02ae00480ab022f02c475040ab8042063408b814b0dc6080c0a580ab08ca045c0b386e3113a02b40c4817b26f102ae0a580ab022d059e3718ca482ab3a1c2348e928213508c14a8108822f00840588e53016239cc0a581170162314c74941378012040a094c1851f39043e004914a821320e4483883b126e13643d88605033e55c493040378b2e12d426e952d2f020604c5b8b5d0ad615e4aee803681471ec43028d5c80df00fc23482e4808362441724009829605f408783bd001207042d19765026e052c0be810f077a002425a804100de6364a968465220238649368fa680df0104037813722a50106051806f02fa052c08783bd015e12d409498d92a5a11947f5814b02fa043c1de80af008246e408488bf1f5624ac17341098012059c298926d02123872094c66306ae3e7c8ab90f90ede150a051c06f02fa052c08780092fe604145f584650146384493690f88147052c0be810f17d60ef47cf406f826e052c0be810f077a02bc004858b0bfe01bc0aa93a7107a3e9c4d28cb680df00240a5817d021e0ef40e085a32eca00240cf858b026e052c0be810f077a02bc26c80a3025207940378f7c83cb052c0be95b3049602bc21280468253162c6d48d9d0cc618cc21280411132225448288b7025210ecc498dac8147))) (q (ReplayFast.packedGroup 6 0xb6a014c0270046007400d8011001e001c010802924b20f5406b81df017500a60078007038e06549d981df037d009e011801d003600440078007004202b4c4698d9006e371c07e81df1bcd008e00e800f00360a54003801100424a7441d8885209a008cc4680372091008e007800700360a5494e883b110a413406f8011003a5eac0a4401d801e006c14a80070cc6136400885970016052c26e801d04d2008c94e80eb02c657b40d78835107620dc3d789cf110a24dc46385f10d02155401394a512da246cac640238036007401180110042052c01b98d91b9d007600880070042052c01b98d9001e006c33184d9097e0994901977302ae00e42328923031646144f38b4f1bc1006e010801b007e03b200dc021022a0044010803720e600440108037015a4f1c00d80fd000e002c010912501ee3ea200dc0110042636470d40118016008480b801b097e003c005800709b2198c00e988d002243340c595511bda099401c4011803a623400d800f0576002c00380111bda031caae904703be436a008c00f000e09a40148023002100a6003866309b212fc0c080388047003c02d8006803b002c00d81cb24b2068c0078afd000d006e00780b70016036a007c01b001e002c854401b800e00a400d854102fa003c0058357295643342a280af01363e7a00dc00f005205f425f8021015a006c0218b0f0792029c0db804709020414c3080231a6e0a8416982dd0b8628a48fc83dc8037003c005804d093a039c007802902fa12fc057800b000e62342818465003a00cc00d951d1fd2092cbba401b800e19e4211800f00160d5c05681b7003501360be8029001e002c0038679015a51940db8047311a0d5c211801b8036003c4218ba2808f003c00580e6803b003c0058e108037003c008c00b20d1003e007805d015e090c003400f801e0044014859702fa12fc0498007004219e406b94ab09ba2facc6084ad002e15ac0a797cc802f070c25640118052165c0be84bf0126008405684e30abe575c02681730fe603f40238016801f03fc0be8029004202b401b8054801700a40078011000e480c0be800b003606242c4987d0022135c00380d1084a083200dc17d00160084004801b22da053200dc00f0022001c33181630f620aec2e780210cf2091a008c17d0016052cc3e83bd1f8e002c0a595e700221ff40079649107a06242c483bd0042016485840118016052c1de801a801f003c0048103001645b4008400f8022003c00583bd003a061caa88db0803b004400583bd001e006e00490a2802300240588ea102d202c46b8810d0015003e00580090162003cc3e8011040a496410840118a9261f400492b50189003e058801b003a35c401080b11ca6045c00581530902582c06587fd0b9e001c14a93bd107624dcc5586492b8600445c6800e803b05a400dc00b001201bc06282bb018e05243fe80850576031c2e780ad036e04dc00d800b0576001c0108679015a033437682b30336007200dc0210446006c08a40858576031c7de406f801201bc878800b030e55446f7406f80420024037914b000e109400584d703121624106406f800e002caf387fd011900fec4691028017052c2e780ad007e002c06581b70ffa008480e8021015a0acc7e882951735002e0be814b0052623401f800b2a3a092c11e8dbd1fa2001c33c8423004208bcaf694751779002e0be814b0052623400380210ffa3ef4037800b1b6602346e0400b8016014c01893a7026620dc0e4822f00e901be01f8fd080b3036400340418e2a5264a8685791a6d00fe0a58029008205f437285093076127401f8fbd008f060481d857928c900fe0be814b005262347f5814b00820414372850908ca002c01f82e51b7901062e780070cf202b40208047086a06dc3fe8084808f0104014814b02fa6234068910501de4122020c02902fa47ac02080d1005205f40a5951d0496060425a84d7000e199c01c4041805205f40a5951d0496060425a84d7000e198c0208039800e18cc2128039285d01060be802923d63faa01cc5290cfe47749e440298012402a00ec00700424a54103401b800e0f94072400f8162398c00382950162508c41d8885209a39f2005c0b11c76003c7b3812b0082002c1ef801b03b20deca55806f1ee1006e2e780410256067c0e080ad036e006cc468f7a8037001c33c84350109003e2e78007004219e415d801d003605dc331800f02c5006e0208021005200e400d8f5a807302dc00e4029803a010400593a707ca0fac41a88b9016e001c0108f731f5e62340c5879925a23dfa00ec0410016008400e81771b56032caa88f5b03160f947b9401d857601040058007003a05b492c80c702f205742dd810907ca16240b2810704450076020801d0382006ea8e824b003500767de800b00820aec084801d07ca6234014955103163dc2014c00b07ca01040038d9d1b3604a42dd401d844e36b40c595508017010402c812b311a001c00e800b03b25a1c01182a50485008ead982df30c1002e7bd85cf000e008433c80ad00163dac132801b0382067c0fa400b9ece001c132800a803b00e402c801d0046011c092988d1eba52ac0148f6c808f05e40259259019e0f240234023807200240ba8059003a3de4b31961708f6553c02585cf015a0bec91194fb1e9e0c440de8f55033e330c6248cd100e6) (q (ReplayFast.packedGroup 6 0x1600181ad09d6290c6384001810a509c002855f011a1f4c9a381ad0382173c0488029000208f42418c5b19e633146788cef0416243c486894f10b254641838309000d00a6a1380050abe02340d68003012600a443c4093811a509c9a38005035a13ac04985732ac9024eaa784410c4e03ec059835901fd024600281ad09d615d4ab2408d835a13acb66956501223f0c1ec808d0be902460d6951f09d6124a046c5731a6d021600281ad09d615bcab24041828e293a002d427281a06b42fa87c10006578cb66400380061c640a54003800a000c042400580821254002940d001a00649f881ad09d62514ba094af2d9a0ad43c085730ad662b40f88091080e45ba020c005281a003400c81ad008202344b4800b315a056c048c1eb03e25f2c2038b5e808306b427585f30ad60104046c26d010b4fc41a64041835a25a42844005a7e2025438480410cd205240d682b7012a165c59384b7010a1b04002408589d602542cb8541262214fc3929528807b00f43f287df1a09020613585ff2c0226942a7407b83665c5a02dc7cb0366016a03cc14b00df138401c405d84d6198c017805c80cb4bfc45f8869054d017632f91de804713ac26e802280af147469587df1a99012e36e82ea808313840614037830612c402086e880230c4c318400f801e012cb12800f0446475c00880390446003c27084c10a09005e1ec81f680231a44b31400f8072130433c8093001e19c400880170446433427086b900ae1a7c2d3827900ca0aac01b907a80af5b2400740178ce2130413d878b2d921a7a008c4eb0645003e007801119ea088a008c03909c246cc01c800f09c22e0c007803919ea138411990d50022005c560967115a654745958181001a0aac11e94390d2645dc3da85c700da15dc6434017801e00e400b82ab2ead005e01c800f19ea1ed411e84e10466107c00890cd21aa1304049805d002e12b4012800d297616fc0b7860520790096270808122ed005e3da823d21aa107c25384e1295e141c3438b53190d004601c8cf509c213040498709076e576cc5f859731821b7c343823d0b86005c86a841f0f6a15b44b085ef190d003e007866d0296015c008803921a600946f14011807256cc344801080bb50e43e8805b87b22d1a02bc0390296003c336849f2b1e5894006917700ae229c8d993aa80af052c01c9625001a45dc00783d12d5200e4b12800d22ee19b424f938d030a563c13d84a70982024c3188313005a1b7c3438711042a0ea469a835e805b002c01c400f8296130401c8093001e175c37e870300ae00b4005907b219a1b7c1558037806e435202cc2f91cd205ba01bc03721a5015e01c84e12b1e589400688a706360164371805680b309ec26086430d35015e27082ab0c6100b626080930072138425686e3075d003e26080930072138425682b5005a003c8644025a9960e1483d400f856a015c01c84e12962017c57a800f004a020202bc4c1012600e427084ad056a00b402b823d0f6a141c36f90d500b2107c81e82270c16339a02cc0390982006c2d04057a99600e2016c58900721384ac7818525b65614b128161001a00b42d09177017e0a242f585ed29965e0402c92351fa200e4a6584c1295e5e0436f846503323ef402d8c052226015c0048e0c80af015c03c8823110a0b2c1f5914c80b700e4bc084c1295e532c11e86df08ca016c02e8f751bce0894099822f0c1601ea02ecdb5045e21245dd860b1f19016e213805b00ba08bc02b8849177e2f1c5dc8bbb00f2113c30581c9091e1a947d7405d80ba182c6e1405da926369a02dcdef045e2eec3058ff080b300e4270836280ab0aac336827b24fa4ce42d3403d99da1f5c6754021807a08bc09993d30041014e11782c6809b0ef4bb240478e06558201fc0950515001e00381a48073001c76a403789aa0f82018c26b08be1a12014c7af022a03fc06b84d101c5009e5e182c317b5008e00380a4804300c407440098012428c00385c4803713840d696472a5a5b34521878105625eb42b99496801f49d402f95510086078409e80868013382400480070cf21a8c78f8103001e43c46969773125a1194418931f126a010c75040099c1200248a481030036017c15d86a309c256d49c682890562087c9eb95c30042009c5ec402189c212cc01086913091008635182bb004256d402f84e1271a0ac410f95c327ae0c4c144813d0966008c013c6df0d4643c4889914d09a219ac1f0838722823a849a3802480472f0434b8c37068e07f45fc4021ab6a4f5c14486610d120044750838721e1007625997408037001c78f401189c2328a007d3d70205002e27091f08013001c1258e0900120244ad982511c49002600482510496002cad98c648017092c15d866903f206a413591d704090026128824b0ef22e641024007803a0044007800b000e008400480230036014c8a591a92282198c075816307da20dc26e86490f5e162446381510be206d4889401b8012004400d8e0880470024008801d00164504b4590f0803b004409b401b80220024081817d0022002c00498d9228100460be80070036003c90180110046001c010803731b2623400e800f015a03f418740238046007400d80110b2e12fc00782bb000e088c0c5961915d2099490181c705b64ecc0d0819480470074008800f0576008c01380292f56) (ReplayFast.packedGroup 6 0x48f3807f1382021406b84650cce029c019822f016e5ddc00680f1006e43c405f817f020a030404a85ad0ed25e4c1578922806f00b401b8114817f00040208fdd0cce09744918927117610ac15740a7896a029c7a780be823b026c05f917d0086035c11780b71755022e08d808a8137093406b4037813600da087c11b0109026e03780df0182026a043c315024604740878086825301bc02f80da80e301c40af40b780e202da044c0891b79022e0458dbc810f021c6de408f811e36f208dc4811b79038e0a98dbc80ff01fc6de4043808636f2022c0451b79017e02f8dbc809712f4025409580820252030c0e300c101663e9805880931f4c0244015892e0052079c36118c1023604680d681df04ec01e40bd81de02f202dc05b0219027604e814a80471fac3d140038046000a044c05f0111022e02f808a810f017c04340b5816a052a064c9c10295031e1e78099867a0332049c0cf05c1016e049805a80d75424b1380b280975f8404c403d81920104063402b80ce00f4320802a807b019c03580f28073077410d811b0096407a012c03d02dd001600280250071016e02d8038824b001431880388243315c01c4007800e00e201bc005006d047eb718038822f5d0401c403f807e00e208ac0052ba9024e0498172803b007401c409981260262036c00500d9044e04983aa817b02f401c4111826a00e2087c093000a205a086c093049d042e00282268213048401c410781261c42082c99d0071040e309803881ff59c401c40fd800a41ea07dc005216503e6c56803881ef047c01c40f1a71a00e2077c0930e1103b6a9b803881d72d8c01c40e9a71e00e2073d46100710396002960481c7562401c40dfa8da00e2060c0c10071036e8e8803881b30014374406980d200e206bc0051fa1034e04980f081a300147b340b9817200e2067c005083d033600284208197001420d40c9800a421a063c00501fd031600290a28187001414140bf800a09fa05dc0050475017e02f8038816f001411e402b812600aa059cb47007102be05f8038815345dc01c40a1834e00e2041c1ab007101ae273803880cf01ac01c4063800a42cc1c28fae80af00e4462865d00d245da02ac03900d2084c8bb4017812600e415e8017168d013600282512165012e02587e10fb61f9c6b2404b80961f7c3f28d6e809735843eb8d6280831c6401c401f8502001601c8005003e465c0a584e130fe3faa00fc039029613848d9901a80332e240548b66800b00e40a594cb203600e40a584e130fe00e40a5804d009619e400c800109c2010437287cf003e0a2416c82d31c9e12d400282d10f5a140c232805504b2015c05788730801015686a825500a9007e01c814b008245dc006801f00c60b748be8e4e803f00e40a584e1009a012c00f841125d5018e01c814b09c2013400086790032010437280831b7a0b8c1258e4f096a001416880b3006604e4281846500aa430c33c86151fd230cc2fe90f080ab00e40418dbd077a00cc86a8f4d1fd619e4bba80630831012e01c84e101f1010601c814b2e82052c25a8e4e803300e436e82a9248e62b400c800d0822012c1a19803095e12d402083810141010601c924700ce1b74c56946d2ba62bfc00084e1003e5d0424b8055016e196c38186ff008e15a402087cc816f00e415486cc809b013472740958072154c02392390cee001a026c039029602ecbab8095001a013204ac3bd012a45f2026c039009a0ef405b40bb82963ef405d94ab0dca0ef47ee8f47203e22a4319988d1fd502ee01c84e101660ef4026819104ea45f400680b7a2ee0a24bad887711763d1c80596991fd502c65548038815f1dbc02b40a983aa2e02050c28505d101ee754906921f2446c7dc8f9e802300040059215031e108c5c5877d007200042ea8423001648540c784eb03622e240088083003e01ec18e91e1170207545b394a906721ce2008d8f70d4e098c28c400b800212d4008900b00162504b4598d9303636f411e84230a8e2ef43be842317762ef430585d4801700e40508001009a13ac03d801f002206c425a952d001602ec232831d0166064413a840505c60a2405b40a18072004480581b1096a000405780d301520644c6c8dbd04020004038823d01425a2c21185d506fe2ef2050d68b007201c425a94af08ca108c050822f03d9028601c84b5295e08f40d88001177602c40509177001a01a48be831d074a0e7c1cc8743178a0d242d58579176d02c601c84eb0366184c5cb81cd176502860498bbd05620c4c10e815f0d1e2da405081d517562ecc1ca81ff175d02a601c81b109d60004a5d9551001a36f48e8938d0c6234bc189815f1f7a3f441178b6916f207445dd4011812600e425a84eb0002000c00780b106b60644b54841f075652ec05481dd001a0042059c039096a02ca05dc03900160b5c16e95b722ed02de80d88731fd502cea5d92830151012e01c82a90095015601c82a90dba1b2a008c05500220bf2058c03909660004007835b032202a4349800a815f024c3808110815b00e40a08dbc815762a401c40a580023ef204dc4290071025613a81912975024e04a8038812309ac465408d812e01c40eb408580f2140a014d1a50071006e7188038800f025427084ac800b13849474003896638da000c039284e052cb668001000606b400281450035)))) (q (q (ReplayFast.packedGroup 6 0x52c03787d300c600140138017001a002c02a80130fa60b840728522804f001400b800d00160154009814b00de1f4c01180270076063c02b403b8fa6052c037801d001a002c02a8062804f0014006800b00aa004c90a40238682019200ec005002e003400580550026052c03787d3004a48541c88b8900ca0d041c64017800a003400580550026052c3e9839b074a48545c08b890fbe1f9c5ca8b910076008a00ac1170295002e006814b0fa60074002814b00de1f4c00a8027096a002c00b4027800a1f4c00980cf0c8e065c1c84015800a1f4c00980cf002a191c0cb8056802b1f4c00980cf029600f46ca8027006e052c00a80d7096a01bc00783e7022608bc5cf403d8fa6004c04940158086022a009c00d02961f4c00a8013003a022402c4013800a00540a5803100020034020806f0fa60154261806b00b60e940098b950fbe2e22009c005029607cc0f78083028e01a4054828902b600c401e807f1932004c027406b829600540068055000201bc3e9805900c7005c259801e802b00140a5803100020034020806f0fa601ac046840700aa130c03180f90029018e0008062811b01ac00687d3029601bc08180cb003a0d040448119000a00c4020838304810226000806f002e12cc25a80c280d700140a58031008243c4002814b000200c4020806b0bfa43e2035c0050296000403781e303ce1f4c081800d0732032c1a080b1062a007463a8031007a01fc020806b0b02154c8f4811880d71f4c2b4870123d208bc17c406381f201aa00ec00513f200743d6405bac36073c059405980b2305460987d71815016602c8c470fca30d202cc7d90fbe30ca02bcb9517021f645c9405584f600da022c0e3008a0222027c005029600c400080411d0a03e43d88e8a804f01541a280ba801b00340a5806f0fa6009c025c04b002d009e013814b00de1f4c5ec84ff00ae2f340638065067e013a02bc00502962f5425987e70fca2f6c0118bdc809f2dac5d58bcf00e6023a025c06f00b61f1c08b81070d7617b4059403b80de12cc15a805a804f00140a5804100de1f4c0008031007a00ec5ef888700d6005c06f80f9096651245ee8615080e0ea45e6833706761f8c013403b8f5e0032012c0050002063a009c02f238d00365ea8bdf0fb61f7c3eb8bdb179a11f45ee40078082052a002c14b00823fac00380052035001e06b8005086a001c1178423016e1542003c0ad0295001606b8013011a052c36f804900760aac0028e4f001a001c25e810f0b7e012c07280b7093a04341178025203d012eb6d862706b2035a024c14b007f01047f540398072052a009c08d0556003425e8007093a052c36f810d00260054024803f0296004c0208f7b000a47ec07087648093004c0a58041000a393c024882101c22c0a024c1c1007e004c046814b0dbe01040028e4f00923e040708545019e042cc1585c70d2631ba024c14b0026003402090f9002600f41f581c1007e0234155800d097a001c24e814b0dbe04340208605192632c406787b10f4218b47bf403f897a052c0028e4f00260234155800d000e127436f810d009e005201cc041209100560208b95220a43e43d891028027001472784bd02960234003801300760aac00686df01ae109424e810d0b12005483a9073061a41a200ac0d7009e00548ab829322a9005680e901f0f62181465840138026005407e80e101a1005625e814b021e004c01d808d05560034003849d0dbe043400a87a10c5a1e342e380630df602dc1178049004a01643f08e691a05005686680cf207a435408580a31fc1004e06b808d02961b7c01d835b019e0014727800d0556099ca88882f110a004c147916106b60f9cc79915520e61814649401384ce0b243aa8ab4800f023400a84bd000e052a006c08d097a005401f4005829633d425e806f0226023436f82ab00b645b405e968700ae001404e951d03022a94009804a800b052c36f800f0556033c002800d22fa52ec3498038813f55d49c09473011d026611782fe811b052c25e811680db02dc1178bb280cb040c06640478206026201dc07f006203fc258806f01ae019400d82b5011a45b40c08aa52a3a33d4007803b001a1a4c0898047045e02a403680f2811b02fc032c037011a393a023c2fd067204c201dc0870686487a018c031201500cea3c80d9008e0f32018c07f0062406c06b84b3017e029c8f3800f045e09840328f46806300c433c8032806318cc80580d704d600ec04f94370cf2010401885ab084630b204fd00b02e23d1a01dc0d7007618cc805826b01ba16c483c403ba016035c135803b013e20ac45d807f0c660c2c294826b012e19e401887690b562ea41e08bd4806700cc72740c1b156452a05fce4f01ae0e14259956d056a4c6c89240a78966047a04aceb100fb19e403e408780aa58ea03ec0371c9d01c614782c72776220201bc14b006712d408780d700e200dc80d804101360474019822f016e062ca5d800d01520a240748465010e2de45dd82c703a201f2043c6672eee4122038c11d006e406c25a804100de02d40058095128e021c05b80d7045e108c2a88070810f01bc02f8043015e03c404381b880e300f4211822f016e3dec824917f177a03dc038833f0f561df204ad01b096a010404d810f010a035c01984650cce5ddc1df4037a03612d4020806f0136) (q (ReplayFast.packedGroup 5 0x4404891931b1d61007e00f800d03aa000c0098be7010e0daa00fc00d025e006436f8003002601041ef8743003e0d2417b80d707ca003a00fc743066e035c001800d03aa03541f28c3110222fd200cc003002602dc012800307be0034011880500320f6461781d303aa2e3c01680b9003e2dc2016c00d039a2e9200fc0d30432050a00cc00d01ae00b41ef801f03a60d9401983a500760b0c00c4033800a07040c9402587be201c011c00d185e0754284857d16e1007e6a982c119f1006615f8cda801304242ae86d900c1000e002800d0012000c00f80230382006c00c921522923a847cc947f1f7220bc8898937024211d407380ab0c920fa414480c122810066002800d0012000c00f80230082070490a80191c7604cc424846502aa0fa407680b101563acc2aa81990a663aa200cc01f001a0704004800301ae008c02096dd10560724019804700f600647dc8ff68033001400681c1242a0f7c7c3871b025e009400c404796464c6c7c34033801201bc033812108ea039c10f83e90249008e06b8041003600847438f7b220204cc135802321ba02c4055819921f217fc0ce4023800a035c0208e87003644040108f7b038211449fc846507d2440c040805d21f200945c44021800a43c200fc00d01ae0f94011400fa1a2035c05b8423045e61d45de4003800601bc02f80af01e204a400681c10236027c284400380120014005800300820042004c00b001a03ec1f28009001e00dc00ac00b1d69003e005800f1d6900260058033001a070402391570012007c00a802100163eaa00fc00b006600340239157001205ac04b804d003d008600580fb296e20ac42381c902d614c4010401f800a07040c7801f16f50026002800b00823e7405591191f72002408d9151055a0042023c033001a01140058b231f5501160058005229900ce020800d038203ba006c0051f7a00340a5402b80164412000c00501620284037806701e2039c00d8041000211d409081092c1a0fa410f8a6d0aba051c3a193230066115c08080f5005500a60058029008a41cc1f49074808b00141289511104e0294212907120c25ea48344043801641d2014c00b096600a436f9074807f046c0a5403d800a452a01dc69919b1009e00290608047003c01b40178682033200ac06f00be03c4057811b025212cca96809f0051002e04d80050296002c006c031007d002e006814b007612cc00586930029002e00587d3029600ec259802700b1002e3e9814b007612cc013800b0026035c006806f008e008c00b8098807700dc00f800c804f01bc025401d910a014a00bc39b019d004e08d804480170074006800b00aa) (ReplayFast.packedGroup 4 0x5c066833f066a0d6c5e1831f16d22ebc0fd870f129a22b417a81330085004e009814a801300240a5401b8036052a000c00102950046014814a800b0014018814a801704a40a540078016052c00380050021016e005915680b304840a5405787d2052a001c0030221015603c810280a714240a540518156052a027c07901e10136005895c8097000cb984047810a052a020c00303b500ee25a814a806b00148a04033800e43e2017c005000e43c2016c005018900ae003802a804b000c164402380060b32010c0052225007e03c80ae803b0014750401988ea052a007c06d0007000c0a5400d8016407a001c00b203e006436f901b003e0a24001801301ae003413591df003a20ba006c00d0006006436f80d707ca003c04a401f800a0034001801300321b6436f80d707ca0104037801f01b6039c028800f004a008c0108e871d423acc0aa8425006a162c33184d5279601da010c00501ce003401791df1056072403a82c117ce17fc010871b2225003e0098041016a003a012c0050082004c06b802d015600cc75090f1004a4522019c0410026035c01680ab006644048918eb1006a049c38d40338156393c0098041005e505441581c90066440c38d91248067004c135822f00e100b6754915522a60d5c0484025a22624d4916871a8047))) (q (q (ReplayFast.packedGroup 3 0x24ac4428023004a000c039828901d6066402085ff00664554a7385ab29a1007600b800f003a477c0b5882f00a22214012828901d6066402085ff0062016a00ec051001e19e401b8017003a3aa4333889e803b006400a80091cf9005e0078029005e00b400b91df04d60084022882f104e20b4418801900b20144495893715ce192401a801d0c5e18a402b8005004e109401e97890cc6135409688d50d5216442ee85d100960132018c01900ad0076016800f002e011401480210032024402b803c802f005c00e4029805e035c9ea800e802f003c33c8036801f406c00d802b203602dc06b822f0036001400780cf00aa) (ReplayFast.packedGroup 2 0x10c002802a8003003c33c80370032000473180110071000e00180510032003c42e882923be2b7433c8037003a00540048017001e008491f8e7c803b003c001885d1052477c01140038136007400180238032014401080590c92003c064840d1d650086754803b008d000e00e8017001e477c0b5882f00a2)) (q (ReplayFast.packedGroup 1 0x1fc0298007013d002e00d800c8007000c02740098006007a002c0010015000e02f80018092000c06b931b00023fda001c07d001d000606b80030002) (ReplayFast.packedGroup 0 0x18001000a0024005803f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40032 : (runProg 6 (evenMask 217) (s40032,get4 s40032 0) p40032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h56 h72 h77 h82 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u18 := (R (R (R (R (R Z7316 u13 13) u52 52) u77 77) u82 82) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s40032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3313 u112 112),(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),(R u1 Z3 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4156,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1641,(R (R Z4839 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2443,Z6858,Z2443,Z2443⟩⟩,⟨⟨Z182,Z3546,Z7644,Z182⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4396 u112 112),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z1862 108),(R Z5123 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6992,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z503,Z3749,(R (R Z7763 u52 52) u116 116),Z503⟩,⟨(R Z1356 u89 89),(R Z4596 u112 112),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2058 u112 112),Z5415,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2940 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,(R (R Z3986 u8 8) u72 72),Z712,Z712⟩,⟨Z1526,(R (R Z4757 u8 8) u72 72),Z1526,Z1526⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6727 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3184,Z7256,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,(R (R Z7395 u13 13) u77 77),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4222,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1657,Z1657⟩,⟨(R u121 Z2529 121),Z6891,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z290,Z3595,Z7673,Z290⟩,⟨Z1180,Z4448,Z1180,Z1180⟩,⟨(R u101 Z1897 101),Z5163,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2805,(R (R Z7023 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z548 91),Z3792,Z7790,(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z4644,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2102 121),Z5452,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z7161,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,(R (R Z4020 u8 8) u72 72),Z742,Z742⟩,⟨Z1544,(R (R (R Z4777 u8 8) u72 72) u112 112),Z1544,Z1544⟩,⟨(R Z2325 u77 77),Z6756,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3204,Z7284,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3403,Z7444,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1040 u116 116),(R Z4288 u112 112),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1759,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1759,Z1759⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z6920 u13 13) u77 77),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3641,(R (R Z7701 u52 52) u116 116),(R Z349 u72 72)⟩,⟨Z1206,(R Z4498 u56 56),Z1206,Z1206⟩,⟨(R u101 Z1941 101),Z5192,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,(R (R Z7049 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z593,Z3837,(R (R Z7833 u52 52) u116 116),Z593⟩,⟨(R u91 Z1427 91),(R Z4680 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2154 108),(R Z5493 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3094 108),(R (R Z7180 u13 13) u77 77),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z777,Z4054,Z777,Z777⟩,⟨(R u27 Z1566 27),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2374,(R (R Z6777 u13 13) u77 77),Z2374,Z2374⟩,⟨Z3247,(R (R Z7305 u13 13) u77 77),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R (R Z7475 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R u18 Z1106 18),(R Z4344 u112 112),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1815,Z5077,Z1815,Z1815⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨Z472,Z3696,Z7739,Z472⟩,⟨Z1245,Z4550,Z1245,Z1245⟩,⟨(R u101 Z1988 101),Z5350,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2900,Z7079,Z2900,Z2900⟩⟩,⟨⟨Z671,Z3875,(R (R Z7851 u52 52) u116 116),Z671⟩,⟨Z1503,Z4728,Z1503,Z1503⟩,⟨(R u108 Z2203 108),Z5750,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3144 121),Z7230,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z804,(R Z4108 u56 56),Z804,Z804⟩,⟨Z1609,(R (R Z4813 u8 8) u72 72),Z1609,Z1609⟩,⟨Z2403,Z6830,Z2403,Z2403⟩,⟨Z3276,(R (R Z7351 u13 13) u77 77),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R (R Z7383 u13 13) u77 77),(R u1 Z11 1)⟩,⟨(R u18 (R Z908 u17 17) 18),Z4168,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1645,(R (R Z4847 u8 8) u72 72),Z1645,Z1645⟩,⟨Z2450,(R (R Z6870 u52 52) u116 116),Z2450,Z2450⟩⟩,⟨⟨(R Z189 u72 72),Z3564,Z7649,(R Z189 u72 72)⟩,⟨Z1148,Z4414,Z1148,Z1148⟩,⟨(R u37 Z1882 37),(R Z5131 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2783,Z6998,Z2783,Z2783⟩⟩,⟨⟨Z508,Z3756,Z7770,Z508⟩,⟨(R u27 Z1365 27),(R Z4608 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2062 u72 72) u112 112),Z5421,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,(R (R Z3994 u8 8) u72 72),Z716,Z716⟩,⟨Z1530,(R (R (R Z4761 u8 8) u72 72) u112 112),Z1530,Z1530⟩,⟨Z2276,(R (R Z6732 u13 13) u77 77),Z2276,Z2276⟩,⟨Z3192,Z7262,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,Z7425,(R u65 Z33 65)⟩,⟨(R u18 Z992 18),Z4250,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2547,(R (R Z6897 u52 52) u116 116),Z2547,Z2547⟩⟩,⟨⟨(R Z297 u72 72),Z3604,(R (R Z7678 u52 52) u116 116),(R Z297 u72 72)⟩,⟨Z1184,Z4458,Z1184,Z1184⟩,⟨(R u101 Z1902 101),(R Z5172 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),(R (R Z7027 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3814,Z7794,(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z4652 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2117,Z5461,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z7165,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z757,(R (R Z4026 u8 8) u72 72),Z757,Z757⟩,⟨Z1548,(R (R Z4783 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2339,Z6761,Z2339,Z2339⟩,⟨Z3208,(R (R Z7288 u52 52) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R (R Z7449 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4306,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1763,Z4926,Z1763,Z1763⟩,⟨Z2594,(R (R Z6924 u13 13) u77 77),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z408 1),Z3651,(R (R Z7719 u52 52) u116 116),(R u1 Z408 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4514,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),(R Z5215 u112 112),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2854,(R (R Z7057 u13 13) u77 77),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z600 108),Z3854,(R (R Z7837 u52 52) u116 116),(R u108 Z600 108)⟩,⟨Z1446,Z4688,Z1446,Z1446⟩,⟨(R u108 Z2158 108),Z5506,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3106 57),(R (R Z7185 u13 13) u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z783,Z4066,Z783,Z783⟩,⟨(R u91 Z1580 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2379 u112 112),Z6785,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R Z3258 u123 123),(R (R Z7334 u13 13) u77 77),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R (R Z7479 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z1110,(R Z4354 u56 56),Z1110,Z1110⟩,⟨Z1822,Z5086,Z1822,Z1822⟩,⟨(R u37 Z2714 37),Z6972,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z481,Z3715,(R (R Z7744 u52 52) u116 116),Z481⟩,⟨(R Z1251 u72 72),(R Z4562 u112 112),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1998 101),Z5370,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2907 u116 116),Z7110,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z685,Z3881,Z685,Z685⟩,⟨Z1507,(R (R Z4735 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2222 u123 123),(R Z5851 u112 112),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3158,Z7235,Z3158,Z3158⟩⟩,⟨⟨(R Z824 u72 72),Z4120,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1622,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1622,Z1622⟩,⟨Z2420,Z6840,Z2420,Z2420⟩,⟨(R Z3289 u56 56),(R (R Z7357 u13 13) u77 77),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R Z7387 u13 13) u77 77),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4186,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R (R Z4856 u8 8) u72 72),Z1649,Z1649⟩,⟨(R Z2460 u44 44),(R (R Z6874 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z193 u72 72),Z3572,Z7655,(R Z193 u72 72)⟩,⟨Z1154,Z4426,Z1154,Z1154⟩,⟨(R u101 Z1889 101),Z5137,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,Z7004,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z515 27),Z3762,Z7782,(R u27 Z515 27)⟩,⟨(R u91 Z1379 91),Z4620,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2070 57),Z5432,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),Z7143,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z720 u77 77),(R (R Z4002 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1536,(R (R Z4765 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u37 Z2287 37),(R (R Z6744 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3196,(R (R Z7268 u52 52) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z7430 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u18 Z1003 18),Z4258,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u18 Z2559 18),Z6906,(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3616,(R (R Z7683 u52 52) u116 116),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z4466,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1933 101),(R Z5177 u112 112),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2833,(R (R Z7031 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z570,Z3820,(R (R Z7804 u52 52) u116 116),Z570⟩,⟨(R u27 Z1403 27),(R (R Z4660 u56 56) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2135,Z5471,Z2135,Z2135⟩,⟨Z2998,(R (R Z7169 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z768,(R (R (R Z4036 u8 8) u56 56) u72 72),Z768,Z768⟩,⟨Z1552,(R (R Z4787 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2348,(R (R Z6767 u13 13) u77 77),Z2348,Z2348⟩,⟨Z3219,(R (R Z7295 u13 13) u77 77),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7456,Z88⟩,⟨(R u21 Z1098 21),Z4316,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1787,Z5058,Z1787,Z1787⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z6929 u13 13) u77 77),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R (R Z7727 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1229,(R Z4528 u112 112),Z1229,Z1229⟩,⟨(R u37 Z1970 37),Z5258,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,(R (R Z7062 u13 13) u77 77),Z2858,Z2858⟩⟩,⟨⟨Z605,Z3861,Z7842,Z605⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R Z4710 u56 56),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨Z2162,(R Z5538 u56 56),Z2162,Z2162⟩,⟨(R u57 Z3118 57),Z7192,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,⟨(R u91 Z1590 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2385,Z6790,Z2385,Z2385⟩,⟨(R Z3263 u123 123),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z3512,(R (R Z7483 u52 52) u116 116),Z141⟩,⟨(R u18 Z1114 18),Z4362,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u108 Z1846 108),Z5093,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),Z6977,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z486,Z3722,(R (R Z7755 u52 52) u116 116),Z486⟩,⟨(R u18 Z1321 18),(R Z4574 u56 56),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2016,(R Z5375 u112 112),Z2016,Z2016⟩,⟨(R Z2911 u116 116),Z7116,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z689,Z3891,Z689,Z689⟩,⟨Z1511,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1511,Z1511⟩,⟨(R u108 Z2257 108),(R (R Z6715 u13 13) u77 77),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3173,(R (R Z7244 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4132,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1629,(R (R Z4827 u8 8) u72 72),Z1629,Z1629⟩,⟨(R Z2429 u112 112),Z6845,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3295,(R (R Z7361 u13 13) u77 77),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R (R Z7391 u13 13) u77 77),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4202,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,(R (R Z4862 u8 8) u72 72),Z1653,Z1653⟩,⟨(R u57 Z2499 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3578,Z7661,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1161 21),Z4438,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1893 101),Z5147,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2801,Z7011,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z531 27),Z3786,Z7786,(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z4630,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2083 57),Z5437,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2955 57),(R (R Z7148 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z724,(R (R Z4010 u8 8) u72 72),Z724,Z724⟩,⟨Z1540,(R (R Z4769 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u101 Z2307 101),Z6752,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3200,(R (R Z7279 u52 52) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3386,Z7435,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1032,Z4270,Z1032,Z1032⟩,⟨(R Z1734 u38 38),(R (R Z4891 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2573,Z6912,Z2573,Z2573⟩⟩,⟨⟨Z343,Z3633,(R (R Z7693 u52 52) u116 116),Z343⟩,⟨(R Z1200 u85 85),Z4478,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1937 101),(R Z5187 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2840,Z7042,Z2840,Z2840⟩⟩,⟨⟨(R Z588 u44 44),Z3825,Z7810,(R Z588 u44 44)⟩,⟨(R u91 Z1423 91),(R Z4668 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2143 u44 44),Z5487,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7176 u13 13) u77 77),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4044 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1559 27),(R (R Z4791 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2354 u38 38),(R (R Z6773 u13 13) u77 77),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3239,(R (R Z7299 u13 13) u77 77),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z7462,(R u1 Z99 1)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4326,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z1801,Z5071,Z1801,Z1801⟩,⟨(R (R Z2642 u116 116) u123 123),Z6935,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z463,Z3690,Z7735,Z463⟩,⟨Z1236,Z4542,Z1236,Z1236⟩,⟨(R u37 Z1974 37),(R Z5323 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2893,(R (R Z7067 u13 13) u77 77),Z2893,Z2893⟩⟩,⟨⟨(R u108 Z609 108),Z3866,Z7846,(R u108 Z609 108)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R Z4718 u56 56),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5639 u56 56),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z3137 121),Z7199,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4096 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2392,(R (R Z6825 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3268,(R (R Z7344 u13 13) u77 77),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3524,Z7634,(R Z164 u8 8)⟩,⟨Z1137,Z4382,Z1137,Z1137⟩,⟨(R u108 Z1853 108),Z5100,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,Z6983,Z2753,Z2753⟩⟩,⟨⟨Z497,Z3743,(R (R Z7759 u52 52) u116 116),Z497⟩,⟨Z1349,Z4586,Z1349,Z1349⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5399 u56 56) u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z7126,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,(R (R Z3978 u8 8) u72 72),Z708,Z708⟩,⟨Z1517,(R (R Z4752 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u108 Z2264 108),Z6722,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3180,Z7251,Z3180,Z3180⟩⟩,⟨⟨(R u18 Z896 18),Z4146,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1634,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1634,Z1634⟩,⟨(R Z2433 u112 112),Z6851,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3303,(R (R Z7367 u13 13) u77 77),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3314 u112 112),(R (R Z7374 u13 13) u77 77),(R u1 Z5 1)⟩,⟨(R u18 (R Z905 u17 17) 18),(R Z4162 u112 112),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1642,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1642,Z1642⟩,⟨Z2444,(R (R Z6859 u52 52) u116 116),Z2444,Z2444⟩⟩,⟨⟨Z183,Z3547,Z7646,Z183⟩,⟨(R Z1145 u85 85),Z4402,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1867 u116 116),Z5125,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2778 u38 38),Z6995,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z504,Z3750,(R (R Z7764 u52 52) u116 116),Z504⟩,⟨(R (R Z1357 u82 82) u89 89),Z4598,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2059 u72 72) u112 112),Z5416,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 Z2942 121),Z7135,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z713,(R (R Z3988 u8 8) u72 72),Z713,Z713⟩,⟨Z1527,(R (R Z4758 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u108 Z2273 108),Z6728,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3186,Z7259,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R (R Z7396 u13 13) u77 77),(R u65 Z30 65)⟩,⟨Z985,(R Z4226 u112 112),Z985,Z985⟩,⟨Z1658,(R (R Z4870 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u121 Z2532 121),Z6892,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3596,(R (R Z7674 u52 52) u116 116),(R Z294 u72 72)⟩,⟨Z1181,Z4450,Z1181,Z1181⟩,⟨(R u101 Z1898 101),(R Z5165 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,Z7024,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3810,(R (R Z7791 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z4646,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2106 121),(R Z5457 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z7162,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,(R (R (R Z4022 u8 8) u72 72) u112 112),Z744,Z744⟩,⟨Z1545,(R (R Z4778 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2329,Z6758,Z2329,Z2329⟩,⟨Z3205,Z7285,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3410,Z7445,(R u65 Z62 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4290,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1760,(R (R Z4901 u8 8) u72 72),Z1760,Z1760⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6921 u13 13) u77 77),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3642,Z7702,(R Z350 u72 72)⟩,⟨Z1212,Z4506,Z1212,Z1212⟩,⟨Z1957,Z5197,Z1957,Z1957⟩,⟨Z2850,Z7050,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z595 108),Z3839,Z7834,(R u108 Z595 108)⟩,⟨(R u91 Z1428 91),Z4682,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2155 108),Z5496,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3097 108),(R (R Z7182 u13 13) u77 77),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z778,Z4058,Z778,Z778⟩,⟨(R u27 Z1570 27),(R (R Z4796 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2376 u112 112),(R (R Z6778 u13 13) u77 77),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3251,(R (R Z7306 u13 13) u77 77),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z7476,(R u65 Z117 65)⟩,⟨(R u18 Z1107 18),Z4346,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1817,Z5079,Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R (R Z6942 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z475,Z3707,Z7740,Z475⟩,⟨(R Z1248 u72 72),Z4552,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1995 101),Z5352,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2901,Z7080,Z2901,Z2901⟩⟩,⟨⟨Z682,Z3876,Z682,Z682⟩,⟨Z1504,Z4730,Z1504,Z1504⟩,⟨(R u108 Z2205 108),Z5751,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3149 121),Z7232,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z806,Z4114,Z806,Z806⟩,⟨Z1618,(R (R Z4814 u8 8) u72 72),Z1618,Z1618⟩,⟨Z2404,(R (R Z6835 u52 52) u116 116),Z2404,Z2404⟩,⟨Z3277,(R (R Z7353 u13 13) u77 77),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3319,(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u27 Z941 27),(R Z4174 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1646,Z1646⟩,⟨Z2451,Z6871,Z2451,Z2451⟩⟩,⟨⟨(R Z190 u72 72),Z3566,Z7650,(R Z190 u72 72)⟩,⟨(R u21 Z1150 21),Z4418,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1883 37),Z5132,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z6999,Z2784,Z2784⟩⟩,⟨⟨Z509,Z3757,Z7771,Z509⟩,⟨(R u27 Z1372 27),Z4614,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2063 u72 72) u112 112),(R Z5427 u56 56),(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨(R u57 Z2948 57),Z7140,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z717,(R (R Z3996 u8 8) u72 72),Z717,Z717⟩,⟨Z1533,(R (R Z4762 u8 8) u72 72),Z1533,Z1533⟩,⟨(R u37 Z2278 37),Z6737,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3193,Z7263,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7426,(R u65 Z34 65)⟩,⟨Z995,Z4252,Z995,Z995⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4882 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u18 Z2548 18),Z6899,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨Z298,Z3613,Z7679,Z298⟩,⟨Z1193,Z4460,Z1193,Z1193⟩,⟨(R u101 Z1903 101),(R (R Z5174 u56 56) u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),Z7028,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3816,Z7795,(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),(R Z4654 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨(R u121 Z2980 121),Z7166,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z758,(R (R Z4028 u8 8) u72 72),Z758,Z758⟩,⟨Z1549,(R (R Z4784 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2341,Z6762,Z2341,Z2341⟩,⟨Z3209,(R (R Z7289 u52 52) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,Z7450,(R u65 Z68 65)⟩,⟨Z1095,Z4308,Z1095,Z1095⟩,⟨Z1765,Z4955,Z1765,Z1765⟩,⟨Z2606,(R (R Z6926 u13 13) u77 77),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z415 1),Z3652,Z7721,(R u1 Z415 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4518,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),(R Z5218 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2855,(R (R Z7058 u13 13) u77 77),Z2855,Z2855⟩⟩,⟨⟨Z602,Z3858,(R (R Z7838 u52 52) u116 116),Z602⟩,⟨(R u21 Z1456 21),Z4690,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2159 108),Z5507,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3110 57),(R (R Z7186 u13 13) u77 77),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z784,Z4070,Z784,Z784⟩,⟨(R u91 Z1584 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2380,Z6787,Z2380,Z2380⟩,⟨(R Z3259 u123 123),(R (R Z7335 u13 13) u77 77),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7480,(R u65 Z127 65)⟩,⟨Z1111,(R Z4356 u56 56),Z1111,Z1111⟩,⟨Z1825,Z5089,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6973,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z482,Z3716,Z7745,Z482⟩,⟨(R Z1252 u72 72),(R Z4564 u112 112),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1999 101),Z5371,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2908 u116 116),Z7112,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,⟨Z1508,(R (R Z4736 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u108 Z2251 108),(R Z5852 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3166,Z7236,Z3166,Z3166⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4126,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1626,(R (R Z4824 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2421,Z6842,Z2421,Z2421⟩,⟨Z3291,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4188,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R (R Z4857 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2488,Z6875,Z2488,Z2488⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3574,(R (R Z7656 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1156,Z4428,Z1156,Z1156⟩,⟨(R u101 Z1890 101),(R Z5141 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,(R (R Z7005 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R (R Z7783 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),(R Z4622 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2074 57),Z5433,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2952 57),Z7144,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u77 77),(R (R Z4004 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1537,(R (R Z4766 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u37 Z2290 37),Z6746,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3197,Z7270,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3382,Z7431,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1006,Z4262,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u18 Z2560 18),Z6907,(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3619,(R (R Z7684 u52 52) u116 116),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z4468,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1934 101),Z5180,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2834,(R (R Z7032 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z576,Z3822,Z7805,Z576⟩,⟨(R u27 Z1404 27),(R Z4662 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2136,(R Z5474 u112 112),Z2136,Z2136⟩,⟨Z3052,Z7170,Z3052,Z3052⟩⟩,⟨⟨Z770,(R (R Z4038 u8 8) u72 72),Z770,Z770⟩,⟨Z1553,(R (R Z4788 u8 8) u72 72),Z1553,Z1553⟩,⟨(R Z2350 u38 38),(R (R Z6769 u13 13) u77 77),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3233 u59 59),(R (R Z7296 u13 13) u77 77),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R (R Z7457 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u21 Z1099 21),Z4318,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1788,Z5065,Z1788,Z1788⟩,⟨Z2632,(R (R Z6930 u13 13) u77 77),Z2632,Z2632⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3668,(R (R Z7728 u52 52) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨Z1231,Z4530,Z1231,Z1231⟩,⟨(R u37 Z1971 37),Z5259,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2887,(R (R Z7063 u13 13) u77 77),Z2887,Z2887⟩⟩,⟨⟨(R u108 Z606 108),Z3862,(R (R Z7843 u52 52) u116 116),(R u108 Z606 108)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4712 u56 56),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2168,(R (R Z5568 u56 56) u112 112),Z2168,Z2168⟩,⟨(R u57 Z3124 57),Z7194,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z793,Z4086,Z793,Z793⟩,⟨(R u91 Z1591 91),(R (R Z4805 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2386,Z6819,Z2386,Z2386⟩,⟨Z3264,(R (R Z7340 u13 13) u77 77),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3517,(R (R Z7484 u52 52) u116 116),Z161⟩,⟨Z1115,Z4366,Z1115,Z1115⟩,⟨Z1848,(R Z5095 u112 112),Z1848,Z1848⟩,⟨(R u101 Z2738 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,Z3724,Z7756,Z488⟩,⟨(R u18 Z1324 18),(R Z4576 u56 56),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5379,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z7119,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z690,Z3915,Z690,Z690⟩,⟨Z1512,(R (R Z4748 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u108 Z2258 108),Z6716,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3174,Z7246,Z3174,Z3174⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4138,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1630,(R (R Z4828 u8 8) u72 72),Z1630,Z1630⟩,⟨(R Z2430 u112 112),Z6846,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3297,(R (R Z7364 u13 13) u77 77),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4210,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1654,Z1654⟩,⟨(R u121 Z2516 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3579,Z7662,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),(R Z4442 u112 112),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1894 101),(R Z5158 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2802,(R (R Z7012 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z541 91),Z3787,(R (R Z7787 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),(R Z4634 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2093 121),Z5441,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),Z7150,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z729,(R (R Z4012 u8 8) u72 72),Z729,Z729⟩,⟨Z1541,(R (R Z4770 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u101 Z2310 101),Z6753,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,Z7281,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,Z7438,(R u1 Z42 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4278,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1735 u38 38),(R (R Z4892 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2584,(R (R Z6913 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨Z346,Z3635,Z7695,Z346⟩,⟨Z1201,Z4482,Z1201,Z1201⟩,⟨(R u101 Z1938 101),(R Z5189 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2841,Z7043,Z2841,Z2841⟩⟩,⟨⟨(R Z589 u44 44),Z3830,(R (R Z7812 u52 52) u116 116),(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),(R Z4670 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2144 108),(R Z5488 u112 112),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7177 u13 13) u77 77),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4046 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1560 27),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2355 u38 38),(R (R Z6774 u13 13) u77 77),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3240,(R (R Z7301 u13 13) u77 77),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,Z7463,(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),Z4334,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1812,Z5072,Z1812,Z1812⟩,⟨(R (R Z2644 u116 116) u123 123),Z6936,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z466,Z3691,Z7736,Z466⟩,⟨Z1238,Z4544,Z1238,Z1238⟩,⟨(R u101 Z1985 101),(R Z5336 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2894,Z7071,Z2894,Z2894⟩⟩,⟨⟨(R u108 Z610 108),Z3868,Z7848,(R u108 Z610 108)⟩,⟨Z1500,(R Z4720 u56 56),Z1500,Z1500⟩,⟨(R u108 Z2197 108),(R (R Z5734 u56 56) u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),Z7200,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4098,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2395,Z6826,Z2395,Z2395⟩,⟨Z3270,(R (R Z7347 u13 13) u77 77),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3525,(R (R Z7639 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1141,Z4386,Z1141,Z1141⟩,⟨(R u108 Z1855 108),(R Z5111 u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2771,Z6986,Z2771,Z2771⟩⟩,⟨⟨Z498,Z3745,Z7760,Z498⟩,⟨Z1352,Z4588,Z1352,Z1352⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5400 u112 112),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),Z7128,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z709,(R (R Z3980 u8 8) u72 72),Z709,Z709⟩,⟨Z1518,(R (R Z4753 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u108 Z2265 108),Z6723,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3181,(R (R Z7253 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u18 Z897 18),Z4150,(R u18 Z897 18),(R u18 Z897 18)⟩,⟨Z1635,(R (R Z4835 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2437,(R (R Z6852 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3305,(R (R Z7368 u13 13) u77 77),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3315 u112 112),(R (R Z7375 u13 13) u77 77),(R u1 Z7 1)⟩,⟨(R u18 (R Z906 u17 17) 18),(R Z4164 u112 112),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1643,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1643,Z1643⟩,⟨Z2445,Z6861,Z2445,Z2445⟩⟩,⟨⟨Z187,Z3550,Z7647,Z187⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4406 u56 56),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1879 37),Z5127,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6996,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z3752,(R (R Z7765 u52 52) u116 116),Z506⟩,⟨(R (R Z1358 u82 82) u89 89),Z4602,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R Z2060 u72 72),Z5417,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7136,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z714,(R (R Z3990 u8 8) u72 72),Z714,Z714⟩,⟨Z1528,(R (R Z4759 u8 8) u72 72),Z1528,Z1528⟩,⟨(R (R u108 Z2274 108) u112 112),Z6729,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3187,Z7260,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7397 u13 13) u77 77),(R u65 Z31 65)⟩,⟨Z989,(R Z4228 u112 112),Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,Z6895,Z2537,Z2537⟩⟩,⟨⟨(R Z295 u72 72),Z3599,Z7675,(R Z295 u72 72)⟩,⟨Z1182,(R Z4454 u56 56),Z1182,Z1182⟩,⟨(R u101 Z1899 101),Z5170,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2817,Z7025,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z554 91),Z3811,(R (R Z7792 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z4648,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2109 121),Z5458,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z749,(R (R (R Z4023 u8 8) u72 72) u112 112),Z749,Z749⟩,⟨Z1546,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1546,Z1546⟩,⟨Z2332,Z6759,Z2332,Z2332⟩,⟨Z3206,Z7286,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,Z7447,(R u65 Z63 65)⟩,⟨(R u21 Z1044 21),Z4292,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1761,(R (R Z4902 u8 8) u72 72),Z1761,Z1761⟩,⟨(R Z2592 u82 82),(R (R Z6922 u13 13) u77 77),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z352,Z3644,Z7703,Z352⟩,⟨(R Z1222 u8 8),Z4510,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1958,Z5198,Z1958,Z1958⟩,⟨Z2852,Z7051,Z2852,Z2852⟩⟩,⟨⟨Z596,Z3840,Z7835,Z596⟩,⟨(R u91 Z1429 91),Z4684,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2156 108),Z5498,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7183 u13 13) u77 77),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z780,Z4062,Z780,Z780⟩,⟨(R u27 Z1571 27),(R (R Z4797 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2377 u112 112),Z6781,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3252,(R (R Z7332 u13 13) u77 77),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z7477,(R u65 Z118 65)⟩,⟨(R u18 Z1108 18),Z4348,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1818,(R Z5081 u112 112),Z1818,Z1818⟩,⟨(R u37 Z2708 37),Z6943,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z478,Z3708,Z7742,Z478⟩,⟨Z1249,Z4554,Z1249,Z1249⟩,⟨(R u101 Z1996 101),Z5361,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2905,Z7108,Z2905,Z2905⟩⟩,⟨⟨Z683,Z3879,Z683,Z683⟩,⟨Z1505,Z4732,Z1505,Z1505⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨(R u121 Z3150 121),Z7233,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4116,Z809,Z809⟩,⟨Z1620,(R (R Z4815 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2406,Z6837,Z2406,Z2406⟩,⟨Z3280,(R (R Z7354 u13 13) u77 77),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R (R Z7385 u13 13) u77 77),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4176 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R (R Z4853 u8 8) u72 72),Z1647,Z1647⟩,⟨Z2455,Z6872,Z2455,Z2455⟩⟩,⟨⟨Z191,Z3569,Z7652,Z191⟩,⟨(R u21 Z1151 21),Z4422,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1885 37),Z5135,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z7001,Z2788,Z2788⟩⟩,⟨⟨Z510,Z3758,(R (R Z7772 u52 52) u116 116),Z510⟩,⟨(R u27 Z1374 27),Z4616,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2064,Z5430,Z2064,Z2064⟩,⟨(R u57 Z2949 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z3998 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1534,(R (R Z4763 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u37 Z2281 37),Z6738,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3194,Z7264,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z7428,Z35⟩,⟨(R u18 Z1000 18),Z4254,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u18 Z2551 18),(R (R Z6901 u13 13) u77 77),(R u18 Z2551 18),(R u18 Z2551 18)⟩⟩,⟨⟨Z300,Z3614,Z7680,Z300⟩,⟨Z1194,Z4462,Z1194,Z1194⟩,⟨(R u101 Z1904 101),(R Z5175 u112 112),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),Z7029,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z560,Z3817,Z7796,Z560⟩,⟨(R u27 Z1401 27),(R Z4656 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2124,Z5463,Z2124,Z2124⟩,⟨(R u121 Z2981 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z759,(R (R Z4032 u8 8) u72 72),Z759,Z759⟩,⟨Z1550,(R (R Z4785 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2342,Z6763,Z2342,Z2342⟩,⟨Z3210,Z7290,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z7451,(R u65 Z70 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4310,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1773,(R Z4959 u112 112),Z1773,Z1773⟩,⟨Z2613,(R (R Z6927 u13 13) u77 77),Z2613,Z2613⟩⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z3661,(R (R Z7723 u52 52) u116 116),(R (R Z429 u13 13) u25 25)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4522,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z5221,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2856,(R (R Z7059 u13 13) u77 77),Z2856,Z2856⟩⟩,⟨⟨Z603,Z3859,(R (R Z7839 u52 52) u116 116),Z603⟩,⟨(R (R Z1470 u13 13) u25 25),Z4692,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨Z2160,Z5508,Z2160,Z2160⟩,⟨(R u57 Z3111 57),(R (R Z7187 u13 13) u77 77),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,⟨(R u91 Z1585 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2381 u112 112),Z6788,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R Z3260 u123 123),(R (R Z7337 u13 13) u77 77),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3508,Z7481,(R u65 Z129 65)⟩,⟨(R u18 Z1112 18),Z4358,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1831,Z5090,Z1831,Z1831⟩,⟨(R u101 Z2729 101),Z6974,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3718,Z7747,Z484⟩,⟨(R Z1253 u72 72),Z4566,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2000 101),Z5372,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2909,Z7113,Z2909,Z2909⟩⟩,⟨⟨Z687,Z3883,Z687,Z687⟩,⟨Z1509,(R (R Z4738 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u108 Z2252 108),(R Z5858 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3168,Z7238,Z3168,Z3168⟩⟩,⟨⟨(R Z826 u112 112),Z4128,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1627,(R (R Z4825 u8 8) u72 72),Z1627,Z1627⟩,⟨Z2424,Z6843,Z2424,Z2424⟩,⟨Z3292,(R (R Z7359 u13 13) u77 77),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7389 u13 13) u77 77),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4194,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,(R (R Z4858 u8 8) u72 72),Z1651,Z1651⟩,⟨(R u57 Z2490 57),Z6876,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3575,Z7658,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,Z4430,Z1158,Z1158⟩,⟨(R u101 Z1891 101),(R Z5144 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,Z7006,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z522 27),Z3780,Z7784,(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),(R Z4624 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2076 57),Z5434,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),Z7146,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4006 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1538,(R (R Z4767 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2299 u13 13),(R (R Z6748 u13 13) u77 77),(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨Z3198,Z7271,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,Z7432,(R u1 Z39 1)⟩,⟨(R Z1014 u52 52),Z4264,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1712,Z1712⟩,⟨(R u18 Z2561 18),Z6908,(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3620,Z7688,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4472,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1935 101),Z5181,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2837,(R (R Z7033 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z582,Z3823,Z7806,Z582⟩,⟨(R u91 Z1421 91),(R Z4664 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2140 u44 44),Z5479,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7172,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4040 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1554 27),(R (R Z4789 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2351 u38 38),(R (R Z6770 u13 13) u77 77),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3234 u59 59),(R (R Z7297 u13 13) u77 77),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,Z7459,(R u1 Z90 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4320,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z1791,(R Z5066 u112 112),Z1791,Z1791⟩,⟨Z2639,(R (R Z6931 u13 13) u77 77),Z2639,Z2639⟩⟩,⟨⟨Z459,Z3670,(R (R Z7729 u52 52) u116 116),Z459⟩,⟨Z1232,Z4532,Z1232,Z1232⟩,⟨(R u37 Z1972 37),Z5262,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2888,(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z607 108),Z3863,(R (R Z7844 u52 52) u116 116),(R u108 Z607 108)⟩,⟨(R (R Z1496 u77 77) u89 89),(R Z4714 u56 56),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2170,(R Z5583 u56 56),Z2170,Z2170⟩,⟨(R u121 Z3132 121),Z7196,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,⟨(R u91 Z1592 91),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2388,Z6823,Z2388,Z2388⟩,⟨Z3265,(R (R Z7341 u13 13) u77 77),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,(R (R Z7485 u52 52) u116 116),(R Z162 u8 8)⟩,⟨Z1135,Z4368,Z1135,Z1135⟩,⟨(R u108 Z1849 108),Z5096,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2740 101),Z6979,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z492,Z3739,Z7757,Z492⟩,⟨(R Z1330 u25 25),Z4582,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5383 u112 112),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2926 57),Z7123,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z691,(R (R Z3974 u8 8) u72 72),Z691,Z691⟩,⟨Z1513,(R (R Z4749 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u108 Z2259 108),Z6719,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3175,Z7248,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4140,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1631,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1631,Z1631⟩,⟨(R Z2431 u112 112),Z6847,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3299,(R (R Z7365 u13 13) u77 77),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4214,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,(R (R Z4866 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u121 Z2519 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3589,(R (R Z7663 u52 52) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),(R Z4444 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1895 101),Z5159,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2803,Z7013,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z544 91),Z3789,Z7788,(R u91 Z544 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4636 u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u121 Z2096 121),Z5443,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),Z7158,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z732,(R (R Z4014 u8 8) u72 72),Z732,Z732⟩,⟨Z1542,(R (R Z4773 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u101 Z2313 101),Z6754,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3202,Z7282,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3390,(R (R Z7440 u52 52) u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4280,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1737 u38 38),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2588 u116 116),Z6916,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3637,Z7696,(R Z347 u72 72)⟩,⟨Z1202,(R Z4486 u112 112),Z1202,Z1202⟩,⟨(R u101 Z1939 101),Z5190,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2843,Z7047,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u44 44),Z3833,(R (R Z7813 u52 52) u116 116),(R Z590 u44 44)⟩,⟨(R u91 Z1425 91),(R Z4672 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2145 108),(R (R Z5490 u56 56) u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7178 u13 13) u77 77),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z775,(R (R Z4048 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1564 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2362,(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),Z2362,Z2362⟩,⟨Z3245,(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R (R Z7464 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),Z4336,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1813,Z5073,Z1813,Z1813⟩,⟨(R (R Z2645 u116 116) u123 123),Z6938,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z469,Z3692,(R (R Z7737 u52 52) u116 116),Z469⟩,⟨Z1240,Z4546,Z1240,Z1240⟩,⟨(R u101 Z1986 101),Z5341,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2895,Z7077,Z2895,Z2895⟩⟩,⟨⟨(R u108 Z611 108),Z3873,(R (R Z7849 u52 52) u116 116),(R u108 Z611 108)⟩,⟨Z1501,Z4722,Z1501,Z1501⟩,⟨(R u108 Z2198 108),(R Z5737 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),Z7228,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4102,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1603,(R (R Z4811 u8 8) u72 72),Z1603,Z1603⟩,⟨Z2398,Z6827,Z2398,Z2398⟩,⟨Z3271,(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3539,Z7640,(R Z167 u8 8)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4390,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1857,Z5115,Z1857,Z1857⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6988 u52 52) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z499,Z3746,Z7761,Z499⟩,⟨(R (R Z1354 u82 82) u89 89),Z4590,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2043,(R Z5401 u112 112),Z2043,Z2043⟩,⟨(R u121 Z2933 121),Z7131,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,(R (R Z3982 u8 8) u72 72),Z710,Z710⟩,⟨Z1520,(R (R Z4755 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u108 Z2269 108),Z6725,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3182,Z7254,Z3182,Z3182⟩⟩,⟨⟨(R u18 Z898 18),Z4152,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1636,(R (R Z4836 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2438,Z6853,Z2438,Z2438⟩,⟨Z3308,(R (R Z7371 u13 13) u77 77),Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u112 112),(R (R Z7376 u13 13) u77 77),(R u1 Z9 1)⟩,⟨(R u18 (R Z907 u17 17) 18),Z4166,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨Z1644,(R (R Z4846 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2449,Z6869,Z2449,Z2449⟩⟩,⟨⟨(R Z188 u72 72),Z3563,(R (R Z7648 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R Z1147 u82 82),(R Z4407 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1880 37),Z5129,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2781,(R (R Z6997 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z507,Z3754,Z7768,Z507⟩,⟨(R u27 Z1363 27),(R Z4606 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2061 u72 72) u112 112),Z5419,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨Z2946,Z7137,Z2946,Z2946⟩⟩,⟨⟨Z715,(R (R Z3992 u8 8) u72 72),Z715,Z715⟩,⟨Z1529,(R (R Z4760 u8 8) u72 72),Z1529,Z1529⟩,⟨(R (R u108 Z2275 108) u112 112),Z6730,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3188,(R (R Z7261 u52 52) u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z7424,(R u65 Z32 65)⟩,⟨(R u18 Z990 18),Z4246,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4874 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,Z6896,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u72 72),Z3603,Z7676,(R Z296 u72 72)⟩,⟨Z1183,(R Z4456 u56 56),Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z5171,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z7026,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z555 91),Z3813,(R (R Z7793 u52 52) u116 116),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),(R Z4650 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2112,(R Z5460 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z7164,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z755,(R (R (R Z4024 u8 8) u72 72) u112 112),Z755,Z755⟩,⟨Z1547,(R (R Z4781 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2336,(R (R Z6760 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3207,(R (R Z7287 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,Z7448,(R u65 Z65 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z4298 u56 56),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1762,(R (R Z4903 u8 8) u72 72),Z1762,Z1762⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6923 u13 13) u77 77),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z406,Z3645,(R (R Z7708 u52 52) u116 116),Z406⟩,⟨(R (R Z1224 u8 8) u56 56),Z4512,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),Z5214,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2853,(R (R Z7056 u13 13) u77 77),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z598 108),Z3841,Z7836,(R u108 Z598 108)⟩,⟨(R u91 Z1430 91),Z4686,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2157 108),(R Z5505 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3105,(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z781,Z4064,Z781,Z781⟩,⟨(R u27 Z1572 27),(R (R Z4798 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2378 u112 112),Z6783,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3257,(R (R Z7333 u13 13) u77 77),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,Z7478,(R u65 Z125 65)⟩,⟨Z1109,Z4352,Z1109,Z1109⟩,⟨Z1819,(R Z5084 u56 56),Z1819,Z1819⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6971,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z480,Z3713,Z7743,Z480⟩,⟨(R Z1250 u72 72),Z4558,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1997 101),(R Z5366 u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2906 u116 116),Z7109,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z684,Z3880,Z684,Z684⟩,⟨Z1506,(R (R Z4733 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2214,(R (R Z5849 u56 56) u112 112),Z2214,Z2214⟩,⟨Z3155,(R (R Z7234 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z815,Z4118,Z815,Z815⟩,⟨Z1621,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1621,Z1621⟩,⟨Z2407,Z6839,Z2407,Z2407⟩,⟨Z3283,(R (R Z7356 u13 13) u77 77),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R (R Z7386 u13 13) u77 77),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4182,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1648,Z1648⟩,⟨(R Z2458 u44 44),Z6873,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z192 u72 72),Z3570,Z7654,(R Z192 u72 72)⟩,⟨(R u21 Z1152 21),Z4424,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5136,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2790,Z7003,Z2790,Z2790⟩⟩,⟨⟨Z511,Z3760,Z7774,Z511⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4618,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u57 Z2067 57),Z5431,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),Z7142,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z4000 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1535,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1535,Z1535⟩,⟨(R u37 Z2284 37),Z6743,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3195,Z7266,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z7429,(R u1 Z36 1)⟩,⟨(R u18 Z1001 18),Z4256,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2558,Z6902,Z2558,Z2558⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3615,(R (R Z7682 u52 52) u116 116),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1932 101),(R Z5176 u112 112),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2831 u56 56),Z7030,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z565,Z3818,Z7803,Z565⟩,⟨(R u27 Z1402 27),(R (R Z4658 u56 56) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2134,(R Z5469 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2982 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z760,(R (R (R Z4034 u8 8) u56 56) u72 72),Z760,Z760⟩,⟨Z1551,(R (R Z4786 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2345,(R (R Z6764 u13 13) u77 77),Z2345,Z2345⟩,⟨Z3211,Z7292,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3433,Z7452,(R Z87 u82 82)⟩,⟨(R u21 Z1097 21),Z4314,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1782,Z4960,Z1782,Z1782⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z3663,Z7725,(R u65 Z434 65)⟩,⟨Z1228,(R Z4526 u112 112),Z1228,Z1228⟩,⟨(R u37 Z1969 37),(R Z5231 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2857,(R (R Z7060 u13 13) u77 77),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z604 108),Z3860,Z7840,(R u108 Z604 108)⟩,⟨Z1477,Z4702,Z1477,Z1477⟩,⟨Z2161,(R Z5535 u112 112),Z2161,Z2161⟩,⟨(R u57 Z3112 57),Z7191,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z789,Z4078,Z789,Z789⟩,⟨(R u91 Z1586 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2382,(R (R Z6789 u52 52) u116 116),Z2382,Z2382⟩,⟨(R Z3262 u123 123),(R (R Z7338 u13 13) u77 77),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,Z7482,(R u65 Z130 65)⟩,⟨(R u18 Z1113 18),Z4360,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5091,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u101 Z2732 101),Z6976,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3721,Z7754,Z485⟩,⟨Z1307,Z4570,Z1307,Z1307⟩,⟨Z2011,Z5373,Z2011,Z2011⟩,⟨(R Z2910 u116 116),(R (R Z7114 u52 52) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z688,Z3885,Z688,Z688⟩,⟨Z1510,(R (R Z4741 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u108 Z2253 108),Z5872,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3172,Z7242,Z3172,Z3172⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4130,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1628,(R (R Z4826 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2427,(R (R Z6844 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3294,(R (R Z7360 u13 13) u77 77),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7390 u13 13) u77 77),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4196,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R (R (R Z4861 u8 8) u72 72) u112 112),Z1652,Z1652⟩,⟨(R u57 Z2493 57),Z6877,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z247,Z3577,Z7659,Z247⟩,⟨(R u21 Z1160 21),Z4434,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1892 101),Z5146,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2800,Z7010,Z2800,Z2800⟩⟩,⟨⟨(R u27 Z528 27),Z3784,Z7785,(R u27 Z528 27)⟩,⟨(R u91 Z1387 91),Z4626,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2080 57),(R Z5436 u112 112),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2954 57),Z7147,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z723,(R (R Z4008 u8 8) u72 72),Z723,Z723⟩,⟨Z1539,(R (R Z4768 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u101 Z2304 101),Z6749,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3199,Z7278,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,Z7434,(R u1 Z40 1)⟩,⟨Z1021,Z4266,Z1021,Z1021⟩,⟨Z1726,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1726,Z1726⟩,⟨(R Z2562 u52 52),Z6911,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3632,Z7691,(R Z326 u5 5)⟩,⟨Z1199,Z4474,Z1199,Z1199⟩,⟨(R u101 Z1936 101),Z5182,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,(R (R Z7037 u13 13) u77 77),Z2839,Z2839⟩⟩,⟨⟨(R Z587 u44 44),Z3824,(R (R Z7808 u52 52) u116 116),(R Z587 u44 44)⟩,⟨(R u91 Z1422 91),(R Z4666 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2141 u44 44),(R Z5481 u112 112),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7173 u13 13) u77 77),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4042 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1558 27),(R (R Z4790 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2353 u38 38),(R (R Z6771 u13 13) u77 77),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3237 u59 59),(R (R Z7298 u13 13) u77 77),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7460,(R u1 Z92 1)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4324,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1799,Z5067,Z1799,Z1799⟩,⟨(R (R Z2641 u116 116) u123 123),Z6934,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z460,Z3689,Z7733,Z460⟩,⟨Z1234,(R Z4538 u56 56),Z1234,Z1234⟩,⟨(R u37 Z1973 37),(R Z5320 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2889,(R (R Z7065 u13 13) u77 77),Z2889,Z2889⟩⟩,⟨⟨Z608,Z3864,(R (R Z7845 u52 52) u116 116),Z608⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R Z4716 u56 56),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z5634 u56 56) u112 112),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z3136 121),(R (R Z7198 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4094 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z4807 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2389,Z6824,Z2389,Z2389⟩,⟨Z3267,(R (R Z7343 u13 13) u77 77),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3521,Z7486,(R Z163 u8 8)⟩,⟨Z1136,Z4370,Z1136,Z1136⟩,⟨Z1851,Z5099,Z1851,Z1851⟩,⟨(R Z2748 u85 85),Z6982,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z496,Z3742,Z7758,Z496⟩,⟨Z1345,Z4584,Z1345,Z1345⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5388,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7124 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z3976 u8 8) u72 72),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1516,(R (R Z4751 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u108 Z2263 108),Z6721,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3178,Z7249,Z3178,Z3178⟩⟩,⟨⟨(R u18 Z894 18),Z4144,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1632,(R (R Z4832 u8 8) u72 72),Z1632,Z1632⟩,⟨(R Z2432 u112 112),Z6850,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3301,(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4218,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1656,(R (R Z4867 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u121 Z2525 121),Z6883,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3591,Z7665,(R (R Z272 u5 5) u38 38)⟩,⟨Z1173,Z4446,Z1173,Z1173⟩,⟨(R u101 Z1896 101),Z5162,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z7022,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z546 91),Z3791,Z7789,(R u91 Z546 91)⟩,⟨Z1394,Z4642,Z1394,Z1394⟩,⟨(R u121 Z2100 121),Z5448,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z733,(R (R Z4016 u8 8) u72 72),Z733,Z733⟩,⟨Z1543,(R (R Z4776 u8 8) u72 72),Z1543,Z1543⟩,⟨(R u101 Z2316 101),Z6755,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3203,(R (R Z7283 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3401,Z7442,(R u1 Z44 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4286 u112 112),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1752,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1752,Z1752⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z6917 u13 13) u77 77),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3639,Z7700,(R Z348 u72 72)⟩,⟨Z1203,Z4494,Z1203,Z1203⟩,⟨(R u101 Z1940 101),Z5191,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2845,Z7048,Z2845,Z2845⟩⟩,⟨⟨(R Z591 u44 44),Z3835,(R (R Z7814 u52 52) u116 116),(R Z591 u44 44)⟩,⟨(R u91 Z1426 91),(R Z4678 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2148,(R Z5492 u112 112),Z2148,Z2148⟩,⟨(R u108 Z3090 108),(R (R Z7179 u13 13) u77 77),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z776 u77 77),Z4052,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1565 27),(R (R Z4794 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2365,(R (R Z6776 u13 13) u77 77),Z2365,Z2365⟩,⟨Z3246,(R (R Z7304 u13 13) u77 77),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,Z7474,(R u65 Z115 65)⟩,⟨(R u21 Z1105 21),(R Z4342 u112 112),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1814,Z5076,Z1814,Z1814⟩,⟨(R Z2646 u123 123),Z6940,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z471,Z3694,Z7738,Z471⟩,⟨Z1242,Z4548,Z1242,Z1242⟩,⟨(R u101 Z1987 101),(R Z5345 u112 112),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2899,(R (R Z7078 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨Z612,Z3874,(R (R Z7850 u52 52) u116 116),Z612⟩,⟨Z1502,Z4726,Z1502,Z1502⟩,⟨(R u108 Z2201 108),(R Z5749 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3143 121),Z7229,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4106 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,(R (R Z4812 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2401,Z6829,Z2401,Z2401⟩,⟨Z3274,(R (R Z7350 u13 13) u77 77),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z176,Z3545,Z7643,Z176⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4394 u112 112),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u108 Z1859 108),Z5116,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6989,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3747,Z7762,Z501⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4594 u112 112),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2049,(R Z5402 u112 112),Z2049,Z2049⟩,⟨(R u121 Z2939 121),Z7132,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,(R (R Z3984 u8 8) u72 72),Z711,Z711⟩,⟨Z1521,(R (R Z4756 u8 8) u72 72),Z1521,Z1521⟩,⟨(R (R u108 Z2271 108) u112 112),Z6726,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3183,Z7255,Z3183,Z3183⟩⟩,⟨⟨(R u18 Z901 18),Z4154,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1640,(R (R Z4838 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2439,Z6857,Z2439,Z2439⟩,⟨(R Z3311 u112 112),(R (R Z7372 u13 13) u77 77),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40032 ok40032)
