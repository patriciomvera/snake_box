import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s21395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112485874379390988) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 8117288049742616723476) (lf 59927477723149) (lf 59927477723149)) (lf 123709890928797) (lf 9445881521099733975230)) (node (node (lf 1237139) (lf 1062958375723958342) (lf 1237139) (lf 1237139)) (node (lf 1515671) (lf 108864268189756) (lf 1515671) (lf 1515671)) (lf 16443613413) (lf 3522869)) (node (node (lf 33537050976269) (lf 8781496930589865377800) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575599) (lf 9445795942803289505896) (lf 12953575599) (lf 12953575599)) (lf 9298226494919463764140) (lf 1966147)) (node (node (lf 8265006124671624773784) (lf 999876089399083020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1679501) (lf 974951) (lf 1080987067146305576))) (node (node (node (lf 1409392645) (lf 806225706689396750) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 120956211920916) (lf 61026184060943) (lf 61026184060943)) (lf 105785658228184424664121374) (lf 141304358904033)) (node (node (lf 117110136348821) (lf 16577790056) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 1044943972181082182) (lf 12953526453) (lf 12953526453)) (lf 9076870068535266394278) (lf 3211601)) (node (node (lf 103914654638229) (lf 9445732839631948070920) (lf 103914654638229) (lf 103914654638229)) (lf 141300197744817) (lf 1144046262788374702) (lf 16107421726)) (node (node (lf 15369412777) (lf 8781695091172493295628) (lf 15369412777) (lf 15369412777)) (lf 14430150867) (lf 8389615723) (lf 1144046258291195948))) (node (node (node (lf 2751668233) (lf 12013699092) (lf 2751668233) (lf 2751668233)) (node (lf 1369121227842879528) (lf 10738073632) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 70925010329633) (lf 3227913)) (node (node (lf 1253401) (lf 8117197971152999383048) (lf 1253401) (lf 1253401)) (node (lf 16845889723) (lf 14898937936) (lf 16845889723) (lf 16845889723)) (lf 132506789388457) (lf 3408231)) (node (node (lf 10805829775) (lf 81373255860236) (lf 10805829775) (lf 10805829775)) (lf 581699) (lf 1153054011597586608) (lf 16107552814)) (node (node (lf 10920940896786378440712) (lf 7305757407988951777294) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1761367) (lf 70926889492541) (lf 1080990369707769956))) (node (node (node (lf 112161730035853) (lf 16577331248) (lf 112161730035853) (lf 112161730035853)) (node (lf 1532083) (lf 8781541988576371720240) (lf 1532083) (lf 1532083)) (lf 15772459235) (lf 3211553)) (node (node (lf 828750302635262088) (lf 8117233999950018412552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115557073053) (lf 127558247841886) (lf 106115557073053) (lf 106115557073053)) (lf 16040943843) (lf 3473779)) (node (node (lf 35736342749213) (lf 8117360102938608271372) (lf 35736342749213) (lf 35736342749213)) (lf 126458200121478) (lf 8121131093) (lf 138553498501216)) (node (node (lf 128105521160329) (lf 122055320911886) (lf 128105521160329) (lf 128105521160329)) (lf 16846151899) (lf 9445872513899808129212) (lf 891811141637423112)))) (node (node (node (node (lf 155655) (lf 891789700019830796) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 103364025614356) (lf 130304812916909) (lf 130304812916909)) (lf 9298167940976811344028) (lf 70927023841401)) (node (node (lf 46732801187861) (lf 974928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466519) (lf 122058407919676) (lf 1466519) (lf 1466519)) (lf 61029942616163) (lf 3522875)) (node (node (lf 10478164998020239958036) (lf 9127460872) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 12819325087) (lf 13503584176538450182222) (lf 92369177608216)) (node (node (lf 319523) (lf 122055186694156) (lf 319523) (lf 319523)) (lf 5436465223) (lf 2023639) (lf 9150620980841263448104))) (node (node (node (lf 2617368583) (lf 98415820800014) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 8707854076080038838292) (lf 131403519221927) (lf 131403519221927)) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 954862087519248530) (lf 17181892736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526441) (lf 127556637229126) (lf 12953526441) (lf 12953526441)) (lf 7047274597) (lf 3342673)) (node (node (lf 121508719763613) (lf 6493893502061884063756) (lf 121508719763613) (lf 121508719763613)) (lf 106115557105825) (lf 141303419363565) (lf 105564391079976)) (node (node (lf 125356406538402) (lf 81373390077966) (lf 125356406538402) (lf 125356406538402)) (lf 981902380739747986) (lf 17114833147) (lf 8265006138411358617658))) (node (node (node (lf 10201669766) (lf 98417028759584) (lf 10201669766) (lf 10201669766)) (node (lf 106114751766697) (lf 122056528871456) (lf 106114751766697) (lf 106114751766697)) (lf 70925010214945) (lf 3260685)) (node (node (lf 88520954929301) (lf 5460875831733246869512) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311931) (lf 17180917840) (lf 68723839311931) (lf 68723839311931)) (lf 1117020816129425576) (lf 3244397)) (node (node (lf 122606352326807) (lf 8707529812508821061644) (lf 122606352326807) (lf 122606352326807)) (lf 15302557900) (lf 2056437) (lf 105565196386356)) (node (node (lf 97318121824393) (lf 108861181181966) (lf 97318121824393) (lf 97318121824393)) (lf 1108007568553951382) (lf 114852675792889672658288700) (lf 1135043461646352504))) (node (node (node (lf 1216014782356905990) (lf 12617932860) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363464596172608782356) (lf 120958090969136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1876069) (lf 3424553)) (node (node (lf 102265185861778) (lf 87970057289736) (lf 102265185861778) (lf 102265185861778)) (node (lf 139100905906333) (lf 129757942218856) (lf 139100905906333) (lf 139100905906333)) (lf 68726792478765) (lf 3449251)) (node (node (lf 10625612834976808796184) (lf 8781442889593360089100) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7047094281) (lf 7852433461) (lf 16913399932)) (node (node (lf 1342130966965354530) (lf 140747018862606) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1810525) (lf 70927023726687) (lf 16577003528)))) (node (node (node (node (lf 548883) (lf 16577036300) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 108861583835156) (lf 15906218125) (lf 15906218125)) (lf 1826911) (lf 70927023808577)) (node (node (lf 83418980840614172431630340) (lf 122057803939920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1368215) (lf 140750105870396) (lf 1368215) (lf 1368215)) (lf 131407277777123) (lf 3522881)) (node (node (lf 14832378013) (lf 122054918258696) (lf 14832378013) (lf 14832378013)) (lf 17114325151) (lf 140203907735783) (lf 16107372568)) (node (node (lf 11611218083) (lf 140746884644876) (lf 11611218083) (lf 11611218083)) (lf 6375989319) (lf 141303956283625) (lf 9150449846254446313516))) (node (node (node (lf 11208302727) (lf 999897533097164814) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 96767761055776) (lf 131403384938639) (lf 131403384938639)) (lf 1144037465621446814) (lf 9482770506747171700928)) (node (node (lf 10671562903) (lf 1112518865097424988) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 8191345269503022563398) (lf 16711622825) (lf 16711622825)) (lf 7047274537) (lf 3277149)) (node (node (lf 121508719730829) (lf 8117206980551277395980) (lf 121508719730829) (lf 121508719730829)) (lf 141300197695665) (lf 141303419363505) (lf 105564659515436)) (node (node (lf 11745435815) (lf 87970459942926) (lf 11745435815) (lf 11745435815)) (lf 12544308438262509879316) (lf 17114816747) (lf 9150611986836148224064))) (node (node (node (lf 1155085) (lf 1062947929088426016) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 140748226822176) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 141302345474209) (lf 3211535)) (node (node (lf 101715631349909) (lf 8117206978352254140424) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221977629) (lf 1044957166320730192) (lf 35738221977629) (lf 35738221977629)) (lf 7449976939) (lf 3162479)) (node (node (lf 10671546511) (lf 720652911562194956) (lf 10671546511) (lf 10671546511)) (lf 15302557900) (lf 2056439) (lf 123157785346106)) (node (node (lf 11879653513) (lf 8707754993589701623822) (lf 11879653513) (lf 11879653513)) (lf 6376104027) (lf 139105067049149) (lf 806222407751811080))) (node (node (node (lf 10604372102) (lf 108859637760070) (lf 10604372102) (lf 10604372102)) (node (lf 12416622741) (lf 130853695766576) (lf 12416622741) (lf 12416622741)) (lf 1603345246266916965) (lf 3178801)) (node (node (lf 119859250970770) (lf 8781370829800298774536) (lf 119859250970770) (lf 119859250970770)) (node (lf 9298010295745849426076) (lf 140753327095916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788191944845590572) (lf 3416479)) (node (node (lf 106113677910173) (lf 891789697402585100) (lf 106113677910173) (lf 106113677910173)) (lf 876635) (lf 16712114357) (lf 1080949682676662296)) (node (node (lf 3288702989) (lf 8560289127390813863950) (lf 3288702989) (lf 3288702989)) (lf 12839366271999406669852) (lf 141304358985951) (lf 1062947927477813256)))) (node (node (node (node (lf 1335443) (lf 1112516660705427468) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 9932767252) (lf 4228259887) (lf 4228259887)) (lf 52232909938719) (lf 70926889394241)) (node (node (lf 117110136283283) (lf 135805524607056) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 8781695117560772362300) (lf 4362543157) (lf 4362543157)) (lf 128108608413863) (lf 3162443)) (node (node (lf 12684861581) (lf 140746616209416) (lf 12684861581) (lf 12684861581)) (lf 70922862469153) (lf 140203773485231) (lf 16107405340)) (node (node (lf 15369347235) (lf 8560289126291302236172) (lf 15369347235) (lf 15369347235)) (lf 6375989263) (lf 1153058410315284664) (lf 1080989266438029356))) (node (node (node (lf 13355835527) (lf 1153019920428040206) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082833550) (lf 8117414157129253093408) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 70925010329693) (lf 9482761497348356702400)) (node (node (lf 14429642899) (lf 1153049059969204328) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751533025091634) (lf 8707863110767084290118) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 132506789404901) (lf 3318163)) (node (node (lf 34636831121423) (lf 5903624713299868942348) (lf 34636831121423) (lf 34636831121423)) (lf 9445602264933595545776) (lf 141303419314353) (lf 98967723868206)) (node (node (lf 8486285992611741450374) (lf 96766553096206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16443482325) (lf 16846119099) (lf 1080981572540874836))) (node (node (node (lf 1206988891270258692) (lf 98418102501424) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 434227) (lf 891809488611885104) (lf 434227) (lf 434227)) (lf 140752589668512) (lf 3227925)) (node (node (lf 720660063086346376) (lf 9445372551661757775880) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100906021045) (lf 127558113624156) (lf 139100906021045) (lf 139100906021045)) (lf 1007723) (lf 3342703)) (node (node (lf 122606218043535) (lf 8707583855704349605900) (lf 122606218043535) (lf 122606218043535)) (lf 127008023044231) (lf 1859795) (lf 138551351017536)) (node (node (lf 15637749897) (lf 1062927584633421838) (lf 15637749897) (lf 15637749897)) (lf 14832853203) (lf 139104664395965) (lf 806232303356608520))) (node (node (node (lf 1204243) (lf 990900781685899334) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 8560289146082511536176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15906709733) (lf 3326257)) (node (node (lf 51129505521685) (lf 7305757404690416893960) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523358271) (lf 8707908158857985982556) (lf 8523358271) (lf 8523358271)) (lf 9298240007368016167116) (lf 3383707)) (node (node (lf 106113677893785) (lf 8560181039900245147660) (lf 106113677893785) (lf 106113677893785)) (lf 1925339) (lf 16443547829) (lf 1080969473886257176)) (node (node (lf 7315234829) (lf 9445777878926756741134) (lf 7315234829) (lf 7315234829)) (lf 123709890978005) (lf 140204578824415) (lf 806222408020246540))))) (node (node (node (node (node (lf 155653) (lf 846775145632071692) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 7305703368091958116372) (lf 12685025453) (lf 12685025453)) (lf 139103053717661) (lf 9445881518900173848766)) (node (node (lf 1728659) (lf 1153030368271532102) (lf 1728659) (lf 1728659)) (node (lf 2023609) (lf 8117459208518689669180) (lf 2023609) (lf 2023609)) (lf 1941733) (lf 3424567)) (node (node (lf 51129237020685) (lf 108860778528776) (lf 51129237020685) (lf 51129237020685)) (lf 12953575583) (lf 9298240007367613317292) (lf 774704902311346204)) (node (node (lf 1008911880453079196) (lf 1062926485121794060) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15906611405) (lf 2040055) (lf 8486529186987256873000))) (node (node (node (lf 1105927) (lf 806232303759261710) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 127553281785876) (lf 7449468967) (lf 7449468967)) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 810733705035423890) (lf 15839158380) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416622761) (lf 1062958370958999622) (lf 12416622761) (lf 12416622761)) (lf 9076843046387410583718) (lf 3244369)) (node (node (lf 121506840682645) (lf 8781695088973470040072) (lf 121506840682645) (lf 121506840682645)) (lf 141300197744801) (lf 1144046262788341934) (lf 94569274638376)) (node (node (lf 15369412781) (lf 8781713105571002810380) (lf 15369412781) (lf 15369412781)) (lf 14295916691) (lf 8389615675) (lf 8264979113515059462196))) (node (node (node (lf 9740061028098481635332) (lf 1112518860265586708) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381430828) (lf 990879885126402080) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 70925010313297) (lf 3178765)) (node (node (lf 18143619751945) (lf 8190984947447971807240) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004373065261234) (lf 15570108496) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 136904835899561) (lf 3457383)) (node (node (lf 12819112095) (lf 8117234002149041668108) (lf 12819112095) (lf 12819112095)) (lf 680003) (lf 958563) (lf 136351119769646)) (node (node (lf 11879653543) (lf 103363622961166) (lf 11879653543) (lf 11879653543)) (lf 122609976631495) (lf 68727329366109) (lf 9150621013826612281444))) (node (node (node (lf 112161730035853) (lf 1112511165563125808) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466531) (lf 11811815472) (lf 1466531) (lf 1466531)) (lf 15772475619) (lf 3277089)) (node (node (lf 10671595667) (lf 8707529810309797806088) (lf 10671595667) (lf 10671595667)) (node (lf 139101174472877) (lf 129757271130206) (lf 139101174472877) (lf 139101174472877)) (lf 16846282987) (lf 3539315)) (node (node (lf 53328528793629) (lf 8191147079233580695564) (lf 53328528793629) (lf 53328528793629)) (lf 7047094343) (lf 8121131061) (lf 16107995236)) (node (node (lf 8560118009301034123400) (lf 127552879132686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1827035) (lf 9335178535360133824700) (lf 98415418146824)))) (node (node (node (node (lf 286727) (lf 98415686582284) (lf 286727) (lf 286727)) (node (lf 130304007577741) (lf 8117414150532183326740) (lf 130304007577741) (lf 130304007577741)) (lf 9298167940976811278492) (lf 70927023841377)) (node (node (lf 83417800140907063963435012) (lf 2023504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564839) (lf 127555966140476) (lf 1564839) (lf 1564839)) (lf 61029942616135) (lf 3350935)) (node (node (lf 10805813397) (lf 999873890375827464) (lf 10805813397) (lf 10805813397)) (lf 17114325179) (lf 13503516619794991923246) (lf 94568200896536)) (node (node (lf 811043) (lf 127552744914956) (lf 811043) (lf 811043)) (lf 6376005711) (lf 113643749955258445950943288) (lf 1117024660258488360))) (node (node (node (lf 4764852231) (lf 12013649934) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 8707908119275567382548) (lf 105015240155279) (lf 105015240155279)) (lf 1144037465621479638) (lf 141303956250849)) (node (node (lf 1237015) (lf 999920075568562268) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 129755660517446) (lf 12953526425) (lf 12953526425)) (lf 57731273498665) (lf 3391829)) (node (node (lf 103914386137229) (lf 7305550241306580729868) (lf 103914386137229) (lf 103914386137229)) (lf 141300197728433) (lf 132507192107185) (lf 16107503656)) (node (node (lf 125356406571170) (lf 8559955861018387841038) (lf 125356406571170) (lf 125356406571170)) (lf 1744981) (lf 16980599019) (lf 9298167921729048674362))) (node (node (node (lf 11275411590) (lf 135800424103968) (lf 11275411590) (lf 11275411590)) (node (lf 864788446912544936) (lf 127554087092256) (lf 864788446912544936) (lf 864788446912544936)) (lf 141302345490653) (lf 3293453)) (node (node (lf 84122774184073) (lf 5903597689503081414664) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 1044956066809086032) (lf 68723570860085) (lf 68723570860085)) (lf 1117024664621465768) (lf 3260781)) (node (node (lf 105014166282383) (lf 8781316788803793485836) (lf 105014166282383) (lf 105014166282383)) (lf 1736908) (lf 2007267) (lf 123157382692916)) (node (node (lf 128104984289447) (lf 8117459183229922230286) (lf 128104984289447) (lf 128104984289447)) (lf 1108003719927611542) (lf 141304224768221) (lf 1144050660901109880))) (node (node (node (lf 1216014783430647814) (lf 16577429564) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716799950966136882) (lf 122057602613296) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 64328745951333) (lf 3162411)) (node (node (lf 119857371906194) (lf 8117288043145546956808) (lf 119857371906194) (lf 119857371906194)) (node (lf 7084401006900703232156) (lf 130857453863016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1639378441399517284) (lf 3187075)) (node (node (lf 10625756950164884652056) (lf 7305757406889440149516) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 180326886850568) (lf 16980582645) (lf 17047617662)) (node (node (lf 1342130966965370914) (lf 8560280120191559106574) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 68725987057755) (lf 115457138711704186634747966) (lf 990890333439754248)))) (node (node (node (node (lf 548899) (lf 990890333708189708) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 8117459186528457113620) (lf 130304812884109) (lf 130304812884109)) (lf 69825498701915) (lf 70927023611969)) (node (node (lf 83418980840616371656237060) (lf 135804584968272) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023591) (lf 8560280145480326545468) (lf 2023591) (lf 2023591)) (lf 128108608643271) (lf 3547567)) (node (node (lf 10537312397) (lf 127552476479496) (lf 10537312397) (lf 10537312397)) (lf 1581121) (lf 132507192058031) (lf 94568469331996)) (node (node (lf 12148088995) (lf 8191345237617185357836) (lf 12148088995) (lf 12148088995)) (lf 7449731143) (lf 141303956185273) (lf 1080980470344876076))) (node (node (node (lf 13355786375) (lf 1044933529370951694) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 8117360113933724549152) (lf 131404458745999) (lf 131404458745999)) (lf 1144036915530088606) (lf 9482770506747171569856)) (node (node (lf 10268893319) (lf 1153042462899437660) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 8560280150977884684358) (lf 16711622809) (lf 16711622809)) (lf 8121032805) (lf 3293533)) (node (node (lf 8117414157133615890572) (lf 8559928838321111941132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197695649) (lf 141303419347177) (lf 125355869110316)) (node (node (lf 15503532199) (lf 8560009904213916385294) (lf 15503532199) (lf 15503532199)) (lf 14832804051) (lf 17114816731) (lf 1117024661869101120))) (node (node (node (lf 147336437276676) (lf 1153019921635999776) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080969475564880040) (lf 8560280130087163756576) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140752589668572) (lf 3293455)) (node (node (lf 101715094446217) (lf 8190993954647226564616) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 1062971565098647632) (lf 68723839311925) (lf 68723839311925)) (lf 8255283307) (lf 3211631)) (node (node (lf 12819095695) (lf 87970325725196) (lf 12819095695) (lf 12819095695)) (lf 1630279) (lf 2023635) (lf 16107651130)) (node (node (lf 15637815465) (lf 8781541969884674048014) (lf 15637815465) (lf 15637815465)) (lf 6241869907) (lf 141304224719037) (lf 1112467182413004808))) (node (node (node (lf 11678113926) (lf 135802974240838) (lf 11678113926) (lf 11678113926)) (node (lf 12685058197) (lf 140749300564016) (lf 12685058197) (lf 12685058197)) (lf 15638241507) (lf 3211569)) (node (node (lf 1286173) (lf 9445453616455050592264) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 140753461313646) (lf 4362592315) (lf 4362592315)) (lf 1639378441399468076) (lf 3473789)) (node (node (lf 123705863954589) (lf 108861046964236) (lf 123705863954589) (lf 123705863954589)) (lf 1486246157188972610) (lf 16980549845) (lf 1080950782188306456)) (node (node (lf 7315267629) (lf 8781650056275731136526) (lf 7315267629) (lf 7315267629)) (lf 12839492374438441861148) (lf 141304358887647) (lf 1112518859460280328)))) (node (node (node (node (lf 10872832134) (lf 1062947927746248716) (lf 10872832134) (lf 10872832134)) (node (lf 3288719375) (lf 990873288056635412) (lf 3288719375) (lf 3288719375)) (lf 69825364451359) (lf 70926620958785)) (node (node (lf 99516339658901) (lf 140749501890640) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 13288210502) (lf 3825639449) (lf 3825639449)) (lf 131407143526599) (lf 3195211)) (node (node (lf 14832345229) (lf 8191345235418162102280) (lf 14832345229) (lf 14832345229)) (lf 96718788228421268288241696) (lf 140203773452463) (lf 138548935098396)) (node (node (lf 15369412771) (lf 8707863078881247084556) (lf 15369412771) (lf 15369412771)) (lf 7449731087) (lf 1121531563521933496) (lf 1080990365949673516))) (node (node (node (lf 13355901063) (lf 846775146168942612) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410574) (lf 8707709967489032486944) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 53332690051105) (lf 3318163)) (node (node (lf 10671546503) (lf 1153051258992459884) (lf 10671546503) (lf 10671546503)) (node (lf 12819341499) (lf 8781650087062056714310) (lf 12819341499) (lf 12819341499)) (lf 128108608659625) (lf 3514795)) (node (node (lf 52229017165839) (lf 6493920523659648335884) (lf 52229017165839) (lf 52229017165839)) (lf 9445602264933595480224) (lf 1153054011731837160) (lf 102266258800686)) (node (node (lf 1384489) (lf 8117360104038119899150) (lf 1384489) (lf 1384489)) (lf 14832803989) (lf 2072701) (lf 1117024664016584800))) (node (node (node (lf 11544002701) (lf 96765009854512) (lf 11544002701) (lf 11544002701)) (node (lf 483379) (lf 108863462883376) (lf 483379) (lf 483379)) (lf 140752589652128) (lf 3277077)) (node (node (lf 828750302635278484) (lf 5903624711100845686792) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021037) (lf 129757136912476) (lf 139100906021037) (lf 139100906021037)) (lf 16040960235) (lf 3482023)) (node (node (lf 122608365592719) (lf 7305703363693911605260) (lf 122608365592719) (lf 122608365592719)) (lf 15436792007) (lf 1728691) (lf 139650862661696)) (node (node (lf 101716705222793) (lf 1071934784022380558) (lf 101716705222793) (lf 101716705222793)) (lf 16846135515) (lf 139104127525053) (lf 1112477078017802248))) (node (node (node (lf 10134659219) (lf 1112510067527876678) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 8707863098672456384560) (lf 1515699) (lf 1515699)) (lf 15906709733) (lf 3375413)) (node (node (lf 33537319477261) (lf 103363220307976) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 8781713149551467921500) (lf 8523341883) (lf 8523341883)) (lf 9298240007368016167084) (lf 3408255)) (node (node (lf 123705863938201) (lf 8707754992490189996044) (lf 123705863938201) (lf 123705863938201)) (lf 15705260236) (lf 16443416757) (lf 6420241642551826022428)) (node (node (lf 33538393350157) (lf 8781713106670514438158) (lf 33538393350157) (lf 33538393350157)) (lf 121510733455517) (lf 140203773386943) (lf 806225706555179020))))) (node (node (node (node (node (lf 286725) (lf 891789696731340812) (lf 286725) (lf 286725)) (node (lf 11879686285) (lf 792714903646765076) (lf 11879686285) (lf 11879686285)) (lf 9298167940976811344076) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 655411) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 12617121852) (lf 1564851) (lf 1564851)) (lf 2007269) (lf 3473719)) (node (node (lf 51131384569877) (lf 8117459179931387346952) (lf 51131384569877) (lf 51131384569877)) (lf 17114341567) (lf 1957999) (lf 131955757334595)) (node (node (lf 1008911880453062808) (lf 1152998479011381260) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14832738445) (lf 2089207) (lf 1080989266169593896))) (node (node (node (lf 1006706695) (lf 1112485874513608718) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 129752305074196) (lf 7449468943) (lf 7449468943)) (lf 123710025162911) (lf 141304224751857)) (node (node (lf 954848893111279762) (lf 15973376110) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416622745) (lf 120959567364166) (lf 12416622745) (lf 12416622745)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 103914654638221) (lf 9445795890026731372552) (lf 103914654638221) (lf 103914654638221)) (lf 106115557171361) (lf 1144045712696983726) (lf 98967321215016)) (node (node (lf 98967590600866) (lf 7305577264003856629774) (lf 98967590600866) (lf 98967590600866)) (lf 14698602707) (lf 8523833435) (lf 8265006135112823734324))) (node (node (node (lf 92919001325703) (lf 1071955127537877012) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381414440) (lf 1062937480238071840) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 53332555735073) (lf 3195149)) (node (node (lf 31338296188937) (lf 8707493781512778776584) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 15838576720) (lf 1548349) (lf 1548349)) (lf 9150666052579048063144) (lf 3178861)) (node (node (lf 14966595743) (lf 8191020978444014092300) (lf 14966595743) (lf 14966595743)) (lf 811075) (lf 111830139851395718072385586) (lf 138550143057966)) (node (node (lf 11342766217) (lf 8560136005003482988558) (lf 11342766217) (lf 11342766217)) (lf 122609976533143) (lf 68726792364093) (lf 1117024664285020260))) (node (node (node (lf 1171471) (lf 1044933531652653104) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 990888681219424304) (lf 1466515) (lf 1466515)) (lf 15504007331) (lf 3326241)) (node (node (lf 12550660253) (lf 8781316786604770230280) (lf 12550660253) (lf 12550660253)) (node (lf 139101174472861) (lf 130856782774366) (lf 139101174472861) (lf 139101174472861)) (lf 1126030764565946594) (lf 3252619)) (node (node (lf 53330676293663) (lf 8560081960708442816524) (lf 53330676293663) (lf 53330676293663)) (lf 5436399625) (lf 8389566565) (lf 16108011622)) (node (node (lf 1342130966160048162) (lf 129751902421006) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1794259) (lf 9445872510601273245884) (lf 9127223304)))) (node (node (node (node (lf 548871) (lf 135799081926668) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 8560136008302017871892) (lf 12684992653) (lf 12684992653)) (lf 9298154428528259072156) (lf 70927023841345)) (node (node (lf 83418980732527781374738436) (lf 120958292295760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564823) (lf 129754989428796) (lf 1564823) (lf 1564823)) (lf 61029808136231) (lf 3408193)) (node (node (lf 10805813389) (lf 1044909887320621064) (lf 10805813389) (lf 10805813389)) (lf 12819226783) (lf 13503584176538449985582) (lf 105563317338136)) (node (node (lf 1368227) (lf 129751768203276) (lf 1368227) (lf 1368227)) (lf 7449747535) (lf 13872528070710259515448) (lf 1080962878158569516))) (node (node (node (lf 9597689991) (lf 16577052686) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 8781713109969049321492) (lf 131404458762415) (lf 131404458762415)) (lf 1008928926708973726) (lf 141303956250817)) (node (node (lf 5838675991) (lf 1044956071842349148) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 130855172161606) (lf 16711688377) (lf 16711688377)) (lf 8121032807) (lf 3178845)) (node (node (lf 121506572181645) (lf 639588118269378572) (lf 121506572181645) (lf 121506572181645)) (lf 141300197728417) (lf 141303419363561) (lf 138549740404776)) (node (node (lf 125356406571176) (lf 8707529813608332689422) (lf 125356406571176) (lf 125356406571176)) (lf 51132995624981) (lf 16980599003) (lf 1080987068756918336))) (node (node (node (lf 92369178402950) (lf 12013797408) (lf 92369178402950) (lf 92369178402950)) (node (lf 8855301943827497320616) (lf 129753110380576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123710025212065) (lf 3326221)) (node (node (lf 88520954929289) (lf 6936615357632695353352) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860061) (lf 1062970465587003472) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664621449384) (lf 3309933)) (node (node (lf 122606352326799) (lf 6493974566855176880140) (lf 122606352326799) (lf 122606352326799)) (lf 1867980) (lf 2007251) (lf 16107601972)) (node (node (lf 128104447402121) (lf 8191246159524894654478) (lf 128104447402121) (lf 128104447402121)) (lf 1108007568553853078) (lf 141304224768189) (lf 1144052859924365436))) (node (node (node (lf 1216014783430770703) (lf 108857020432435) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716797751741530132) (lf 127555160834096) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1603340847951945826) (lf 3195179)) (node (node (lf 119859250970780) (lf 8191075019440519381000) (lf 119859250970780) (lf 119859250970780)) (node (lf 9298023808194401697964) (lf 140753058660456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1639370194860933164) (lf 3219847)) (node (node (lf 10625756967207516225564) (lf 103363488743436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 745551) (lf 16712114405) (lf 139654620758136)) (node (node (lf 1417261) (lf 8707854072781503954958) (lf 1417261) (lf 1417261)) (lf 68725718605853) (lf 115457138711704186634616894) (lf 1044933528968298504)))) (node (node (node (node (lf 1204359) (lf 999897532962947084) (lf 1204359) (lf 1204359)) (node (lf 1062952877965025420) (lf 8707754996888236507156) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 53332690034719) (lf 70926889590881)) (node (node (lf 117108257235091) (lf 127555362160720) (lf 117108257235091) (lf 117108257235091)) (node (lf 2023575) (lf 8707854098070271393852) (lf 2023575) (lf 2023575)) (lf 131407277777095) (lf 3162439)) (node (node (lf 12684861589) (lf 129751499767816) (lf 12684861589) (lf 12684861589)) (lf 35738222010401) (lf 140203907735727) (lf 95667980976156)) (node (node (lf 15369314467) (lf 8560280119092047478796) (lf 15369314467) (lf 15369314467)) (lf 5302181903) (lf 1153058410315284712) (lf 1080981569856520236))) (node (node (node (lf 10134610055) (lf 1112516660839645198) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 8191147090228696973344) (lf 855780697969049742) (lf 855780697969049742)) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 14429659287) (lf 1044957171353976926) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 8707854103567829532742) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7047258153) (lf 3342685)) (node (node (lf 1302559) (lf 8707502790911056789516) (lf 1302559) (lf 1302559)) (lf 141300197630113) (lf 132507057856689) (lf 16107536428)) (node (node (lf 15503515811) (lf 7305703364793423233038) (lf 15503515811) (lf 15503515811)) (lf 121510330785941) (lf 17114816699) (lf 1135039060378615872))) (node (node (node (lf 147337511018500) (lf 891811144321777712) (lf 147337511018500) (lf 147337511018500)) (node (lf 1080969475564863656) (lf 8707854082677108604960) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 123709958095008) (lf 3326223)) (node (node (lf 101715631349897) (lf 8707502788712033533960) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187741) (lf 1153043558988234832) (lf 106115557187741) (lf 106115557187741)) (lf 893035) (lf 3285391)) (node (node (lf 14966579343) (lf 8117288045344570212364) (lf 14966579343) (lf 14966579343)) (lf 6912925767) (lf 2056403) (lf 123158187999296)) (node (node (lf 12416524425) (lf 9530114062) (lf 12416524425) (lf 12416524425)) (lf 8255152219) (lf 141304224653501) (lf 806225706286743560))) (node (node (node (lf 11678236815) (lf 13289021510) (lf 11678236815) (lf 11678236815)) (node (lf 16443220149) (lf 8191345257408394657840) (lf 16443220149) (lf 16443220149)) (lf 15638241507) (lf 3244337)) (node (node (lf 18143888187405) (lf 96766150443016) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 8560289170271767347292) (lf 4362592303) (lf 4362592303)) (lf 132507057823917) (lf 3539325)) (node (node (lf 123705863954585) (lf 8117459182130410602508) (lf 123705863954585) (lf 123705863954585)) (lf 1794253) (lf 16980549813) (lf 1080956279746527256)) (node (node (lf 4094009357) (lf 8707908115977032499214) (lf 4094009357) (lf 4094009357)) (lf 12839492372788973043740) (lf 141304358887615) (lf 1071955126732570632)))) (node (node (node (node (lf 872488965) (lf 1112518859728715788) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 999880487445594132) (lf 7449485359) (lf 7449485359)) (lf 105785658228184424664186958) (lf 14167680482238152835136)) (node (node (lf 117108525703317) (lf 14765416540) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 990900775847329862) (lf 8120639541) (lf 8120639541)) (lf 131407143297191) (lf 3342667)) (node (node (lf 14832607389) (lf 8560280116893024223240) (lf 14832607389) (lf 14832607389)) (lf 106115691421857) (lf 1144046262788374758) (lf 95668115193886)) (node (node (lf 12148121769) (lf 8781650055176219508748) (lf 12148121769) (lf 12148121769)) (lf 184724396580942) (lf 1153058410315186360) (lf 1117024660526923820))) (node (node (node (lf 13356032135) (lf 891811142442729492) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 891800692518862880) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010329681) (lf 3547567)) (node (node (lf 14429708439) (lf 5903588682303826657288) (lf 14429708439) (lf 14429708439)) (node (lf 138001528627387) (lf 8781713137456840015942) (lf 138001528627387) (lf 138001528627387)) (lf 132506789404841) (lf 3391845)) (node (node (lf 52231030431759) (lf 6936642381429482881036) (lf 52231030431759) (lf 52231030431759)) (lf 9445602264933327044768) (lf 1085498367919587504) (lf 105564793733166)) (node (node (lf 26940786663433) (lf 8560081961807954444302) (lf 26940786663433) (lf 26940786663433)) (lf 16443416725) (lf 68727732019293) (lf 1135039062526099552))) (node (node (node (lf 13691486349) (lf 135801497845808) (lf 13691486349) (lf 13691486349)) (node (lf 417827) (lf 8117459201921619902512) (lf 417827) (lf 417827)) (lf 6913040483) (lf 3408153)) (node (node (lf 828746454143238280) (lf 6493920521460625080328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 130856648556636) (lf 139100906021021) (lf 139100906021021)) (lf 15906726115) (lf 3359091)) (node (node (lf 8191210140627843072142) (lf 792710505600253964) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14362927238) (lf 9224480056518695862450) (lf 16107880534)) (node (node (lf 128105521225897) (lf 1152999578523009038) (lf 128105521225897) (lf 128105521225897)) (lf 1810651) (lf 9445872513900345131228) (lf 806241099449761800))) (node (node (node (lf 1220755) (lf 999907980940656710) (lf 1220755) (lf 1220755)) (node (lf 1564857) (lf 8707908134668730171440) (lf 1564857) (lf 1564857)) (lf 16443580645) (lf 3391797)) (node (node (lf 51129505521677) (lf 8117414143935113560072) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 8707908159957497610334) (lf 8523341871) (lf 8523341871)) (lf 8855504637150434525356) (lf 3441023)) (node (node (lf 123708011454617) (lf 9395896332) (lf 123708011454617) (lf 123708011454617)) (lf 1810637) (lf 991351) (lf 1080958479038251036)) (node (node (lf 59927477755949) (lf 6936696429023057936404) (lf 59927477755949) (lf 59927477755949)) (lf 123709890928845) (lf 9445881521099734106334) (lf 806232303625043980))))) (node (node (node (node (node (lf 548869) (lf 891811141905858572) (lf 548869) (lf 548869)) (node (lf 15906250925) (lf 96766955749396) (lf 15906250925) (lf 15906250925)) (lf 8265136760400524181660) (lf 2105473)) (node (node (lf 46732801155093) (lf 1466448) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466535) (lf 120958896275516) (lf 1466535) (lf 1466535)) (lf 1892455) (lf 3506491)) (node (node (lf 51131384569869) (lf 8191246156226359771144) (lf 51131384569869) (lf 51131384569869)) (lf 12819325103) (lf 69826438324271) (lf 85772107743256)) (node (node (lf 1335331) (lf 120955675049996) (lf 1335331) (lf 1335331)) (lf 15906480269) (lf 2023655) (lf 9150611973642008690728))) (node (node (node (lf 1543626759) (lf 891811142040076302) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 130851816718356) (lf 97318524477583) (lf 97318524477583)) (lf 122610245099679) (lf 141304224686305)) (node (node (lf 954862087250813074) (lf 17181335680) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622837) (lf 122059079008326) (lf 16711622837) (lf 16711622837)) (lf 1908841) (lf 3293521)) (node (node (lf 121506840682637) (lf 5903597691702104670220) (lf 121506840682637) (lf 121506840682637)) (lf 141300197728441) (lf 132507192107241) (lf 102265856147496)) (node (node (lf 125355869667490) (lf 666610815545278478) (lf 125355869667490) (lf 125355869667490)) (lf 14430134419) (lf 8523833403) (lf 9298167918430513791028))) (node (node (node (lf 92369178402950) (lf 891811143248035872) (lf 92369178402950) (lf 92369178402950)) (node (lf 132503030849705) (lf 120957017227296) (lf 132503030849705) (lf 132503030849705)) (lf 70925010313249) (lf 3244301)) (node (node (lf 10330428900450345598996) (lf 8781280757807751200776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 15972810832) (lf 35738222026805) (lf 35738222026805)) (lf 1080992019110461608) (lf 3195245)) (node (node (lf 88521357582479) (lf 8559955859918876213260) (lf 88521357582479) (lf 88521357582479)) (lf 15369674957) (lf 2023669) (lf 139649654702126)) (node (node (lf 15637749927) (lf 891790796914212878) (lf 15637749927) (lf 15637749927)) (lf 1108007568553951430) (lf 114852675792889672658419772) (lf 1117024664419237990))) (node (node (node (lf 1215997190170861574) (lf 1062947930162167856) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482805) (lf 1062946276331094064) (lf 1482805) (lf 1482805)) (lf 1053968771944571042) (lf 3375401)) (node (node (lf 14698143901) (lf 6936696422425988169736) (lf 14698143901) (lf 14698143901)) (node (lf 139100905971885) (lf 140752387571806) (lf 139100905971885) (lf 139100905971885)) (lf 1941613) (lf 3408249)) (node (node (lf 53330676293661) (lf 8707655913298387664908) (lf 53330676293661) (lf 53330676293661)) (lf 7047012361) (lf 8389566517) (lf 16644964472)) (node (node (lf 1342130966965370924) (lf 130851414065166) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 2056411) (lf 2089087) (lf 12013600776)))) (node (node (node (node (lf 286739) (lf 12013633548) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 8707709960891962720276) (lf 15906349229) (lf 15906349229)) (lf 9298167940976408625308) (lf 70927023808609)) (node (node (lf 83418980840616371656237074) (lf 135804450734160) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023615) (lf 130854501072956) (lf 2023615) (lf 2023615)) (lf 108203214755541699262988326) (lf 3440961)) (node (node (lf 12684894365) (lf 120955406614536) (lf 12684894365) (lf 12684894365)) (lf 17114325167) (lf 132507192090799) (lf 123155503644696)) (node (node (lf 1859747) (lf 130851279847436) (lf 1859747) (lf 1859747)) (lf 5436465167) (lf 13872496543863466164280) (lf 1080969475228434476))) (node (node (node (lf 10134560903) (lf 990890333842407438) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 792721500716531744) (lf 131403519221903) (lf 131403519221903)) (lf 1144037465621479582) (lf 9482770506747171700960)) (node (node (lf 10268893331) (lf 1112516666074136668) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 140750776959046) (lf 12416524441) (lf 12416524441)) (lf 66527500754985) (lf 3195229)) (node (node (lf 121508719730837) (lf 78074720927756) (lf 121508719730837) (lf 121508719730837)) (lf 106115288670369) (lf 132507192074417) (lf 95669054717996)) (node (node (lf 6912548903) (lf 6493974567954688507918) (lf 6912548903) (lf 6912548903)) (lf 64327672045589) (lf 16980598971) (lf 9298167925027583557696))) (node (node (node (lf 11275534473) (lf 1044933530578911264) (lf 11275534473) (lf 11275534473)) (node (lf 1080961229026328744) (lf 130852622024736) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 141302345490593) (lf 3162383)) (node (node (lf 88520954912905) (lf 78074452492296) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977645) (lf 1153042459476590672) (lf 35738221977645) (lf 35738221977645)) (lf 1925227) (lf 3342701)) (node (node (lf 122608365609119) (lf 6936696424625011425292) (lf 122608365609119) (lf 122608365609119)) (lf 1867988) (lf 2007219) (lf 105565599039546)) (node (node (lf 12416589993) (lf 8560181040999756775438) (lf 12416589993) (lf 12416589993)) (lf 1794139) (lf 139105067180253) (lf 806221308240166920))) (node (node (node (lf 9961593105864873598982) (lf 108863664291910) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12685090997) (lf 129754184122416) (lf 12685090997) (lf 12685090997)) (lf 1603345245998456930) (lf 3309867)) (node (node (lf 119859250954386) (lf 8707583853505326350344) (lf 119859250954386) (lf 119859250954386)) (node (lf 9298023808194401697948) (lf 130857722298476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1639378441399517228) (lf 3391869)) (node (node (lf 10625756967207516209176) (lf 8117414146134136815628) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 876623) (lf 16712114389) (lf 139654889193596)) (node (node (lf 4094042157) (lf 8781641049076476379150) (lf 4094042157) (lf 4094042157)) (lf 12839492374438441861204) (lf 141304358985967) (lf 1112516660436992008)))) (node (node (node (node (lf 1335431) (lf 1044933529236733964) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8781541973183208931348) (lf 1433647) (lf 1433647)) (lf 53332690001951) (lf 70926889590849)) (node (node (lf 117108525670547) (lf 135805256138832) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361316282518) (lf 8707908141265799938108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 131407277777063) (lf 3539273)) (node (node (lf 14832345237) (lf 130851011411976) (lf 14832345237) (lf 14832345237)) (lf 35738221944865) (lf 131407411994799) (lf 123155772080156)) (node (node (lf 12148121763) (lf 8707854071681992327180) (lf 12148121763) (lf 12148121763)) (lf 7449862223) (lf 9445854497302812360888) (lf 1080987067414741036))) (node (node (node (lf 11208351879) (lf 1071955127135223822) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410598) (lf 103364830920736) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332690051153) (lf 9482770504547611443392)) (node (node (lf 10671546515) (lf 1062977067421630568) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 8781641079862801956934) (lf 1531963) (lf 1531963)) (lf 8121032745) (lf 3162463)) (node (node (lf 18144022421519) (lf 8781289767206029213708) (lf 18144022421519) (lf 18144022421519)) (lf 7121298999747529801888) (lf 141303419347121) (lf 136350985551916)) (node (node (lf 15503581351) (lf 792711605111881742) (lf 15503581351) (lf 15503581351)) (lf 14295916693) (lf 16846250171) (lf 1144046259633373248))) (node (node (node (lf 147337511141389) (lf 96762392371248) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466419) (lf 103365904662576) (lf 1466419) (lf 1466419)) (lf 1153045214564941984) (lf 3195157)) (node (node (lf 6789122479188201341064) (lf 8781289765007005958152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399665325) (lf 122060555403356) (lf 103916399665325) (lf 103916399665325)) (lf 909419) (lf 3309935)) (node (node (lf 14966841503) (lf 8560009903114404757516) (lf 14966841503) (lf 14966841503)) (lf 98531217821735768159698950) (lf 2056371) (lf 16107700288)) (node (node (lf 15637881001) (lf 990869989521752078) (lf 15637881001) (lf 15637881001)) (lf 14967087323) (lf 141304224522429) (lf 1112470480947937288))) (node (node (node (lf 95668115988614) (lf 16577511494) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 8560280138883256778800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876195) (lf 3309873)) (node (node (lf 33537319477269) (lf 8560081958509419560968) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592287) (lf 9445732885811436437596) (lf 4362592287) (lf 4362592287)) (lf 139104396091565) (lf 3359103)) (node (node (lf 123708011454623) (lf 8191246158425383026700) (lf 123708011454623) (lf 123708011454623)) (lf 1925325) (lf 16443547861) (lf 1080958478769815576)) (node (node (lf 7315365933) (lf 8781695092272004923406) (lf 7315365933) (lf 7315365933)) (lf 12839492374438441811996) (lf 141304358756543) (lf 1112519958971924488)))) (node (node (node (node (lf 1409359877) (lf 1153019920293822476) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 1062930883168305172) (lf 61026184060967) (lf 61026184060967)) (lf 105784551419033653416149022) (lf 141304358969585)) (node (node (lf 117110136316053) (lf 15570722920) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 999907975236288582) (lf 4362543145) (lf 4362543145)) (lf 9076870068535266394310) (lf 3178833)) (node (node (lf 88521223348365) (lf 8707854069482969071624) (lf 88521223348365) (lf 88521223348365)) (lf 106115691323553) (lf 1080995317913796782) (lf 123155906297886)) (node (node (lf 15369347241) (lf 8707908114877520871436) (lf 15369347241) (lf 15369347241)) (lf 5839167571) (lf 8523849851) (lf 1135039059036438572))) (node (node (node (lf 1122313) (lf 1112497969544347668) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 108862389141536) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 3383707)) (node (node (lf 14429642887) (lf 76974940848136) (lf 14429642887) (lf 14429642887)) (node (lf 16845873339) (lf 14764703824) (lf 16845873339) (lf 16845873339)) (lf 136905372803301) (lf 3457381)) (node (node (lf 10805829783) (lf 666609716033650700) (lf 10805829783) (lf 10805829783)) (lf 9445602263833815416992) (lf 1153054011731837104) (lf 123156980039726)) (node (node (lf 57727649128457) (lf 8707655914397899292686) (lf 57727649128457) (lf 57727649128457)) (lf 1098999269653364884) (lf 70926889492573) (lf 1144046261780856928))) (node (node (node (lf 13691617421) (lf 12013928496) (lf 13691617421) (lf 13691617421)) (node (lf 1482931) (lf 8191246178216592326704) (lf 1482931) (lf 1482931)) (lf 15504023779) (lf 3490077)) (node (node (lf 828750302635278472) (lf 81372987424776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472885) (lf 140752253354076) (lf 139101174472885) (lf 139101174472885)) (lf 16846266603) (lf 3424627)) (node (node (lf 1318945) (lf 96766418878476) (lf 1318945) (lf 1318945)) (lf 15436669062) (lf 8389599349) (lf 16107962464)) (node (node (lf 128104984289417) (lf 120955809267726) (lf 128104984289417) (lf 128104984289417)) (lf 14967070931) (lf 9445872513900345131196) (lf 846775145363636232))) (node (node (node (lf 14161191059) (lf 1044943977214443590) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 8781695110963702595632) (lf 1515687) (lf 1515687)) (lf 1908965) (lf 3424565)) (node (node (lf 51131384602653) (lf 8560136001704948105224) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341855) (lf 8781713156148537688168) (lf 8523341855) (lf 8523341855)) (lf 9298240007368015970476) (lf 3309953)) (node (node (lf 1008894837821505688) (lf 990868890010124300) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1941709) (lf 1040503) (lf 1080987066475216926)) (node (node (lf 59926672416781) (lf 720657309608706068) (lf 59926672416781) (lf 59926672416781)) (lf 139103322218709) (lf 9445881521099734106302) (lf 806241099718197260))))))
set_option maxRecDepth 524288 in
private def p21395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15121b9c69b06e51a1634c837284f31a1413c46838d0609e258cc39516312da62c38b7a8d1f0e9c3474b5f8b0e2da25a2c58316892cfe2c18b3e855b160c1564b478b062d1a5a0c587168117f62c285fc8c0b161430245ff8b0a17fa2cdc5830b35165e2c185968b2b160c2ca46038b0a180a13bc25f04ed128e2c384a2894b161c252449f8b0e127a582c587160912862c384a083bb16240ee43c78b120f1a1e4c58907910f362c483cc8987130c5af4c4f852e034413880a2989b0df41dc8c4b890a0d42617c3db185d089e11382968daf1ae436b4c4988e611f42ae4c4786fa0d32622c4d503f22e525d2c3d7089a2e9261fc0cf187d31060178c40863f0c7c11682529887121c2634c4180620a5a61fcc3b014930f6268850c987700540234c398d4219140294c3783be013a61ac5c507e530ce0eb8296986300dc1188072985f0f642ae4c2d976213c20f0c1e1052d30ae0ec81ac98230f8c0aa8c108c8b1bb43224c11982203aa614c5b305ad309e2e284ee984b08546124b39803a06fc02a8b39048930960fe87348f3f08543cf4c23805a011a5b9c30116e60cda365c36f06da17143654c21888e0fca60fc00503c9307618b8242983700640d34beb80e200545f546798d1619e260cc3a10ab92e7e0ea8b9e8d971b2c2774c1788fe06a260ac017034d304e0788c11802a01c2607c13500e9146628c837a981b02c45cc4c0b87e2302635786a08d8f1b1c37686a097030df45c046578dda195a603c28d066d2e065c08404980b0ee41d98bfe97bf1924331816e97030ee41d98c008dcb2f7c2f9842b0b122e0232cc6e50cb10b0e13082c297170f5c5c54c03805a012a332c68b0cc930065ff837a96ff16245bf4bff89c613842ae4bfd829a174a5fdc3dd0b762fe6088840a9577005c10a81a68d570e341c58aba8cbb197435545d3889e174a5fbc5fb085d2fd62f9852096b30df45ac4bf38ae615725f8c5af05852fae0868beb00b92fbe155833697db034c14b4beb86ea03aa5f4c0cf00912f9e01680728c9b1a2c32646d58a5a17bc29046638daa198a5f2c67304851abe37686ae879716241e546cb8d961ac41f94be387ae10ba5efc3d70be62f7a5f0c3d717bf112c2174bdd81fe0fca5edc38117b311fc1a64bd780fa17925eac02d00e12f4e03e8bd187c603aa5aac38516a92f3e00e8054979b19dc3534bcb86de2ee25e4c5890b0a10ca5e3c375178b16242c2842a9787099c0d44bc18a6214822e9c5f3085d17362e685d30ab92efe019835e977b08d42924bbb86ee14b424a851c97732eb402a424b8406092a5dbc5c50402041c2778bb5961a015a5d9c4ef17631b34359432386460ccc14b4baf84ca098c00d4bad961a13ba524cad7088a29225d5c0d500912ea61c58aa6967b00740df8b3c974f12541af4b8388de0c6c5c186bc8a2b18e428a86328cef1ae433b4ba5829a10b25d1cb0b06bd2e860f08b9f81a601325cec37d07760d2a5cdc02101ea014a5ccc04b00920abc06d4b97828e052c14b4b958042016458684ec8d9b1ae43664b938702018a5c8c37908591a3e05c83c88c031614185868e85af1614300419784c20b5c13b8197171f01f400d42b18562078a04dc25f01360a9413b4b8d825204841df4b8b889a102a34ec69d06e52e26326868b0d5116662c185988c831b94320459d8b0616725c3c4ef170b1944592c6ed0d8d1be62c18b248c470c14311833c8573096c15c46f78df21bda5c1c6f10d192e0605e8b7f87420f2a5bec6b70dd61a7a33fc6e90cfd2dee0d984a296e315f414e8b708d030c3c28f463d8c7a1a025bcc5850b5217f25bbc25f05be0a842ba827696eb161c25c8b6896e709fc11a4b718b1e09ac5b7c67d0dcd2db60b586450dda1982348c63d0d211b0e36d86c28dbb160c2b882a70b2d1976378865c8c7f18fc36e854496d719f432e4b6988be128a5b3c68d0cfb1bc433e468f8b6a1802334c68f0dd219a25b2c2610b0a16d42ae423b83f21354277423984720a2c11d4b63815e03720dcc18d0371196e36a865a8bcb0f7407545e18bca15242f04b618b1202d41d083c896bf160c2b68b4696b7160c5ad4b5d8ae6178a5a1c58316850cfe2c381b508ca1282070c5490aaa0efa06cc0e10502036219dc33f04fa0cea5adc2b10ade166a3e4c7b30f9218343e54b5982460eec2034b5780fa03aa5aac12700b92d4e15781e2823f047c02e4331813a0172190c33106420a5a5a8c211070e017a096c385025a0172156c2ad0b392d362c18b4c969f0e0402f4b4d856216725a5c20500bd2d2605a80de968f0ac42cd4b45856616725a1c2b30b352d060db845f09412cfe2b68594967b015459dc241167319143768672966f01c4039804b009202f418682af161519ae375866a966b041c2e2805716670fcc598c6490d631b54358466f80560e54034463b8c7619ba597c4db06f52cb658781e48cdb1bb43364b2b844201aa587cb0f0cd92ca61f1837a964f135c10e81e4964b15ac2cc4b2383be012a34ac6eb0d292c8600b804a963f13542764b1d83a2012a58dc66b0dd6190a58cc02b00d52c5e0ec804a962b0dbc0f24b138c86193e375864e9623033414b4b0f8dda1942586c6cd0d72192a585c58703660a5a584c19500352c1e1c0834c960b06cc25041dd816a0f220e5c1dd03960a5a581c1910035) (ReplayFast.packedGroup 6 0x97c6ce40af816602bc00d4d9f871e01aa204c1290bae10226cec129065a175c1774d9b8172006a6adc49b06c1019e01280668df7167c6ad85c90dbf1b7c37d4d99871e01b22c5c5630b15365e31e86f49b2b21d41b188869b27161c2c2851c9b2300ec1af4d8f86ca244a6c6cd8d1b1e0d9c4844d8f953636361b1836912051e163c2878b096a1f123c2c4b709661e126c5c3ab1b0d3626268838d0d092cb60128b2d0c85361e2768d8588d20d3a5e0c5f31781360e0ff84ee9b0304d42164d7f8206140c598cb3107e135f6019835c881f0f441c58372881310241ba840e9af70c3411b4d79817602c40244bad975a01626bbc1110bc935d61f18145085935ce0a08bd49ae32e241ce4d6f8c96194c02a800100d135b626a81e88a070084081805289f713ec1bb85029ad7144c0db84a09ad30f8c07645ad8b5616b41bd4d6785fa17aa6b2c0170355358e119814b00e9358610e81e69abf00cc5d34b4786fa0dea203c385024e101a261c4c316b60d3a2b5c6370c6a15ac5a3458f8ac6163a6aec03900e5356e2cf85ea9ab30be418d44238a92153421183c9051a0b5a17bc2f70635355e04380c69aab136c27f4d5387ae0dea302c3110c0935465898d1286130c245ab4cd799ae03aa197c52f065d353e0888d4d87ba101a6a5c217163135261bc84068857112c2154c77877a31da6a3c3e31a8b044c5ab4d43803a03f40294d41821605145ab4cc58b06131227ec50309fa16ac6624d3f829a01c25e1c55909c902465e1809089bf137c26e83b90766157269ec33504a934ee32a86a899d7120c6754d398906311a69bc4ed161a015269ac02100a934ce32786709a63117c1af4d2f8436193c3358b2b1a5b002c68c4d2b8c9e19ba694c3e302b92f4e0aa8bd29a4f07540e28b0300f60a5a692c2c30b6e0dea691c469160d32fe1c98cbe82b305640384d2189aa1a12330cb250cc1347e26a83729a3b2f541868be69a3708840364d1989aa07cc0f24d1789aa079234dc0ef0d3603aa35dc03306be1aec1ae4b2b87362caa68ac385023601722c5c29d0b15344e1128b189a230a4411b4d0f8816101c2b985ab0ab916d62da830b0bfd0c2618480ee9a1b05545ea4d0b87420efa684cca119b6195435a4c0d981a0122683c29701a6308a682c0bd0799340e26884ec83c307340f04d01872e1a1267fc29702a608ac03b422780e2089c0394cfd854a09da67dc23104660a5a113c30d044d33e60168b1c874f0e9c1e54ca18876328267bc21700e533d608b8cf380fa03ba678c07f07860ea20cdc19b00351a2615c85458d121512677c035006e0a5a676cc6b06a133ae10381ac99d30edc6354ce7802e06a2672c4d503f207a458d805699c710cc2168ce18be6116a66fc13500d12cde08b8b3699bb00f414b4cdb873204ec0344cd980d22c4c0294cd7881a03bc34dc3090d353356061870699a7120c62c4cd1870e0844030465b8cb6192265cc5711971333e1bf847906993336051857b0149332e0a68bd4999330c45cb8bd4998f137c662c4dd0ab91a760f884d7179e193434e4cc383e22f3a660cc2f0aba137c1bd4cbf89ae0dca65ec37f06f532ee0c7849308cd32e61538598996f050403b432f97e208bc618814b028e2e5c0e5832f04a532d60a08c7e99670c1c34d4c7b826a31ea36ac64b0c8618ec32786d499630dfc241834c995f2c6c5934cad994e1944322805697e70a8c2bd82768417082c5a744f986fe11e41bd835f06ba0d2427c8493074216b45f94cab89060d422d4c6390c6e16a43024ca988be1282653c21b163109e63618278994b01c401a829699470e841e44c838736320a650c3d107e12c4606a8b10993f19340294c9d8a6a11ec27e4bbb8be62eea64dc20500b532660198048990314b42e985f3190110ae2f9842a816f02dc05d801a965b193c034406f965a01ba64bc5bf09e5325624a835a992700cc00d4c9186f2174a647c5bf09dd32365b0835c9917086c645865100d5322e33684d504360dcc00981e4988331040234c8984721c52643c1d304a932161c0805c990700945954c8186f21472628c18f18a131fe0858b5698fb00e463dc21700ed31e60c6801a98ef0edc2ae4c75866a14c41294c738206008402c4c7189de31be1b883f298db042c59b4c6b88ee12142ae4c6987c6174a633c5f30c69319606681c898c700cc0254c618d061bf262fc3d10d0931762f3850898b700740294c5986fa0eec1a84c57845e01ca62ac4950a3d314e012806881a307fc5e740c98192034414b4c5188ea1246248846697e308bc03a4b7b804a01aa5b8c03900ed2cde03e80a48e270f641ed84770ab91bfe02a800100d51bc626a86ef8436079a376c5b506160b0a375c22116311ba626882210a191b8e10a87128dc311345f141db80722e9a0e4c1c903b60a5a36dc03900e11b56035800b03c91aee0168b368d57158c5b8458d89c61b52247c581091d15f62be858c8b1715f42c5458f8afa163a2f6c57f0bd917ae2bf85ea86af0d041ab426984b209a2135c25904d509b612c826c8d3709845f8469387121aaa344c6930d111a2e374869a8d071ba434146558d1619521b9c6ed06e5197e35d865e8d7f1b6c35f46df8de21bba35ec6f10d791ae635c86fe8d0b1bac34246d18dd61b4235bc6eb0d6d151637185448d371b7c2a246998dc2)) (q (ReplayFast.packedGroup 6 0x3c232ecb3b1b790e7e1c68ea6818f031c32e839e9d670a8414b4eb1897a14f2757c03906be3ab66ae81b71af53aae0058d169d5311341eb8bf69d4f13442854bb1976213ca1e5c3cb08653a961068de8886316242c284309d4707f42e284f29d430784588804e9d3f05046bb4e9d84ba0d8274dc3a103ba028a74cc0f701193a5e0618a189d2b05542164e938032028a748c4d107261a12747c7570ed63a3618286029d1713547094b4984ba02a405282a51691119e0c784669d1313540f984ee9d030c5c7404e87886e23b2742c1fd0b8a3a0e26884ee98e307f42e280ff18e1303e607816c9d0308740f7824299e7044c6794e7f8bc618c273ec5e70a4934461468d109cf71b14002866b1a3139e618182e1066d30d61e88c349cef061c68b4e758cda345a739c25f04c606a253ac44514e9122e2458e50979b2f34120407b819601ec0524e7183aa071414b40ef822a03ba737c273042939b62348b1e9cd702c414b4c1d83fa3072734c6d71ca1399e3668b1e9ccb10fc5244237860e08da731c1870351394626b8e5098fb04d463e4e6183fa309a609c1551825397e12e801a963f07cc58f4e5d842e357272cce5909e5056e119815b00ed396e70986ad1b8d30ce0e38c32892f134435086d31b9a125c2864dff810203c224bc5e71bfd06e624b81b89cb3395c1224bb39b8e17145d94e57964a19ca72ac07d022a028a729c3dd01d932961f18ca49a1f343c1bd4d7b8db635ec6ae4e51843a142a0d8cbd503622f9a6e1cdc31bad393e1c28e3499eb0f7467a4e4d805a2eba5bbc1ad16ee095251cc25f04c606aa0acc03502b113fe1ba837909fd089e01c86db028e089a500c5870b1200e41b049fd828203b2479c8f3020e040c4fe48f39472040450048eb91e6110c4754e4b8b0e0d8235dc02d175e1aea660c3831981328607e8ca0848f06b46b2824700e534061e884d71a0113ee29a84fa9c930e341c48ab69c8f099413080ee95ef10fc2248af69c8b01c40a882269c8705540384e4187562cc271ec07d022a38f271fc07d1c7b09cc0544e3b805a2fa26ebc43f1bad38e63508dd89c0f35c40294ca580fa03c25cbcb97194937562c480bd052d33162c38cc49ba7032c6114db184e606b2283c36f0a0d17b630585ec9b1f08046ea46ff871e1bfa2c5c29d0b1532762278e068de30d8c6c746ab840e32721c3c1f30de1096612c86aa84270e1c10945a7853a36c217dc2fb0b4d31a62558dd2881311442044c51828a31a2031c38500c51dbe1c083508d1f1384628425d8b121a3a12dc25b04ba1db626b81e88eb71db43ad86170edd38de19482549c6b0f741bd4bf987ba2fe2719c319048538c60ec804e96fb00cc5f4450787a210dc2838dd916fa1082717c6451c5b1a846fa46818d021472715c02100a5117e22f84bb160938a6221839c819309cc63c80c90145389e2dd84f29c4b11fc1a74e2387022d2a710c0c301152f5e08b8bd69c3f0f7408e840c98cb043c15d814301d107260e4804918ca012a0e4c031005e2c440e4804e9c3b05141f1810f01d5084e109805e9c370f446bf45998566166270cc1ff171337d45c48e009a5b1a7c32786a10cda086c6968dde9c2f009466d4e1587a20fca2cac56f0b290fe61d983f91801384e1a083d107221a126a0c3e31a8132ae1bf8caa9a9b0e146a64e118cda3462707c0f100fa04ca706c39900d12c5610d8b151bbd0f1e1d083c696df0f44680458b9b622dbc2c54c35886e36243568c3498f300f463c45c9816a036a2d1c5a30b9133f62bd809f19f936c62b1826a96cf04a47054b2d8ac636c237ac1d1034d0ae62d182b8861f0c3c301431b84d62d9c18d463d871e2cb462d45ed8b3e0be433d867d0c7a1bdc34686f50bda0c6c21d85c8990f14e46434e0b8bae102a2d3c5a70bd915c65c48056854f15c41534683804e00a434142a7854e166a6bccd7100a932b60fc8058981b07c46564beb82822faa0d8c30d0092012c6bc8c0d01a606c414b4e098ade2d0a703c5f7029e10ba702c28d07910abe15782969c070b8419d4e0181fa015a6ffc435085d04c6120829f0485018e09880629bfb07ec08380568bb317642ae4dfb8072006a6fcc11300b934ce6ef8d33048137de10d82409beb11141ce4df3841a017a031c20d00c537c6289853c9ac3135c6b04c0998120fca6f7c22f1ab904de013813700d137b600b833f06bd127e22f849e9bd72cec02b413f810204fc0754de9824a016a6f3c2730349379608a8bd29bc707140c681a49bc301ec06580a69bbf086c0354ddd9ae2140a6edc1730db5376621b8dd787160e726eac5c509a22eb26e9c1af1ba311742474dcf8072126c1af4dcd871a0e726e5c1f100a9372637e85ec80c30e1c10980609b8f03fc21d8c3587a230d26e2c1f309aa0e746e1c6c709d937060f8821b167936fe2dd84ea9b7b07fc02a4bcb83fe2f2a6ddc0bd079113ee23d84fa9b730d7405a8b98993f0fcc64f86b49b6f020c1d44db58ae60efa6d9c14d0db52cc659880569aaf0a6c6ab4db1853a15f266ec03b19b936be1c0834a9a9b046c6a64dad82aa03c21d8c019014d0e7e1cf83b09b5700e41ae458f84da19f4373858e9b532dbc1364da7803206a26d2cce7008d368e1be83489b430d7c1e54095812a006a3a9c74d0eae0b1c3a94a9783f207d454b4d9d84c2) (q (ReplayFast.packedGroup 6 0x25cc1c685ff06d22aa43b8cad3154917fe7178d42875f17fc6eb408b802233e41d788bf19f2022c46f45818b022d1a33dc00700a518de6eb8910883f23041e88dcd00720d7c2438dab07820e34353869f0dae1adc1cf8c7d083d0ebe00883af1282007433d8637088a288233dcad306d2288a31fcdcd0d42191476746379b9a17fe73f86a0875f0ebc2dac1550db516061e4855517850ebe008808b018600e42688dab06be121c1d78dcd075a1a8435380f301f22c9436b839f042e2dc405e83c9074a0e844c3837d081a36fc6d143af887e26221d6cdcd0d4e1aa433286d702d631f41cf429f888a10fc4c9408b80722e6c03cc64b0dae0d7c2438eba8023286478f807908f6007c2c0887112e221b455085b5153a363c0088a9f02aa01c45cd86470c8203d400f80c30046010c25a8c4480232e6c32486b10cc6191c32c86410c8603d400f80c309a2328421d8b6f1c2a0eb41d7816f068a003400885bd0c7e010c045867b053e09aa2dac0f51e62311a2d5ccff1581118e23184a08b031b6c03c8155080b1414195c0391b5637b472f4169879202f436d407999f2242403c8a18811b0efc1a7407992fa11ec54d8b9b0c92198c07a80c30a0a05a41cb890d06da00e41af84931b5628045cd86490d62191c32c80f509ce10d456083c300f2181c2c08abf06fa0f5c1bd815500ee10bc11585b10bfd01e667c80d9018601e456485390ee204cc19581550ef205943b94079886a0f5c5a38405003e030c04680790b6a055421785f109c9101621a83ab06fa368c5a3840508fa16ac443855c82d300e41af848717361924331864b0dae03d406184d10a12142c10b8b71026a05ac0b486131c86030c31b8539159116d60aa80f10b6a10ba31bcb9b0c92198c07a863699ff10ec55f46378a0a18dc486c90d02d518de01c835f0932280421a888715920c4618885a985023912188c03914020c8467f85930b5218dc115831116e1243609a86da88f733e423d890d11d123f61b48a4a88f711ec78c890d08f633e478f86f1173a0e4c67c8f2711fa3cd423c89149e6b0d34791c37f122923f667c81f911fa19143508f229e671a8432281f911fb015c79588fc921b243423d8113193524361b28cb108f624341b38ac31e57074c23f8db0921b2a1423d8b9d12fa2b1426b8bb7157d15c677f81d3102d11ee711857112fa15c423d8f2b12193cc62348c44921b33e448683531b193cbe0aa80769e5b07e42764f2b88f615c41b38ac288f715c478f8571143211ec569c47f188d11ee79580f5018600742b88b9b0c86191c32c8cb108f611fc00e835303a614141a783ab0126099c0d681a903da080c0c7818d150a129476c8f05098d11ee0e98571068211ec23f834f075634040498ad304ce06a400b8e4288f711ec5664f2b8ae22902792c36913153a561f18e948ae315c41b28f268ae333e479283650ae21bc2794c4451bb915c61c98cf91962245423f834d06fa07e42b84f2586ca3c92643c203190d36fe2348dbe9e4f33e445f4f2599f223a22b8ceb30ae23c8e6fa890e9e4311e41a44f1f99f2242278ec3e302aa03aa78dc15519493c262e283f6998f001468b4c61998e3c2218ac31518c13c660898c849e2f11241ce4f158aaa177a788c0b50799374e3638d02941f283c0818f109a0f0cd422881849837374c68345d981e203ac08782c28ba317442ec4af7888a2bda052c0fd143501fe1da807f01492a5660d81c3839e070c14b4a5582860aec7294a3b947603ec0838a54947728ec07e8a9485ab0b540784f13820227125bbc29104fe036a23dc2070a6a074c23d8b7709f53c460808a94941f283c0838a289e1f0e344f944c5894a1312786c07d0216028a16cc2d901513c2e067804e9e13176c1c185009e0f04ec3374e6384e2398a782c5391b1e2b3a781c3050a413c0608a8b568997161c2c184ca84ab0cac12a4eff84be098c0d24c878656321a662c03506063312759c0fd01ea238247ec0fb01fa23f2662ccc50352097c7594efd8406047460d85e4837300dc0dc424d8656093273fc6451d8515462a385510b0a39fa627c10b189d3bee36e878f0f4218443ce4ef98b823a0a77bc1410db5092e194824a849f14bc1274ef59a82237a779c495192a364428e86810792155416b4ef187321a12777c5bf1d053bb610b86d49dd719345e74ee98d620fd2773c03306c11fbe3f787ed052d148e2c285229dcb00cc0234ee387a20fba749c2731d253b8600c80a89dbf0dc41f74c4f80fa313a749ce931bcd3b762df8abe9db7363c55f4ed989a22eb261fc123187d3b5e0678c36975b17040808bac9b63080c6d84ec786523b1a76ac03316393b4e6818aea9da3160c2c286369d9f07e45e74ecd830a02c40c14ec58c9a3b0a2fac539092a3b146c885f503953b2e11286d58daa0152762c5391d89317e1cc8c5e9d57015432586430c76193c755806a9d932c446204ec7840609526c7c1071b1d3b1624a8ba70996364401e8593052e17d611685f50a453b0e0fc8054984303f42c0c5bf184115fe2bf85810a1139561398e54836300b40d84091801e061c0484ec18cee3a0270ac43b1c293afe0168b169d7b21dc43a8cc9805a2eac6644ebb9cba0e7a729c1111ca527f608883dd13f93ae60818eb78b7e2eb2734ce690c953ad618c816e9d4f063c00d4b3b87ba) (ReplayFast.packedGroup 6 0x59c22282d70e2a057417485f30e8a1d1c2b386fa80df082c104808b109e22dc40b883309aa0e3c36a8d2d000a00041ce816500dd0b9629e853f094e181c2c587430c4a187c31587450e8e1cfc2b385ed04d50b5e12181650e39082e10585a305da0b9432286a105ae21341f783f285db082c2ea82d704c2097c21482ed06262294172864b0cee022c1c1821d048510a6107820a87df0e3445242d784160b5c2948383041e1cd216bc20b0b46022c11f828504f60cf41c1884d0a9e0b94325867705ae149c2cb852b114e0c6412284b7096a1e4427a87b085af13dc42682e50c8a1a841f9838f09b60fbc1c1808b0aae0a14290851f0bce0b5c24a852b089220e403a803908520d72224c64b0d7219dc22483190c3a12dc12244f7909a115c17286450d420fcc1c4838f0c92198c1f7808b110621e427b88268a57213422b82e50c8a1a841f9838f0c92198c1f7808b117222b441984f788920c6407e8c0e87e70e746fa844911650116022801a85cb115c105838305ca022a1f7c20b07062134104808b042e13dc2dd85db0a56112471986730cee1abc3538537102637d41b683f307de03cc07c83ab1c7e1fea29bc08b109a0e0c10b852b1c6619cc322820b05cb08fc02b80f3041e0b92295c20b09ee176c2ea85bb07062134104881f1166111407e8e010c92191435886a107e60db46fa44f788ae082c1c1826104be13dc02b80f3041e0bc227bc20b0116085c1c1826104be192c33b82430626083c176447986a60d8c143828504f60a2443f83651c9a1fba105c08b109a21a418b823f08f20a1413d8337041613dc3ab44ff804a377a23cc869011621341c1823f050a09ec19b83170e610e0e1c184578412203a1c1c1f101150bae18b873c85cb0a1413d826104be0bac17885d5067908261c08df3041109466ef882a847b030c384421183da2d3a104c8690116213418b8209047e0a1413d83370aae153c3c085e30417098412f87490e9e0b2c3ac420984222b52074c37107e9022e42f886d109a022c415820904160944015838f01d203cc02b86430c8a193c350823d00d10946105820903da0d940fc8a210fe1082e105820901d203cc12886430c8a193c35087e7071e009431e823d99b604d411e8df5159d09460798b9b18b6015c3ea87f1022a08043ef420b8412082c32180e901e62f0c02b423d84c2099459d420b8c9e0e3c1308265047a01a466d81350e96082a11ec023175d082e31b887c8413082440780e90226153c2ad83bf1b5d08263c0880e81cf193c34f8df48117082c42f884d10da022c1c180e704122e6c32286a1026a098413280f107c608f44178dd9106108f61c7813b1e5222aa104c13504c209943fc813b01e20f8c40a40e7901e022c07380e9850a0a24130826501d234a472340e79736191435086490cc603d40428287050a098413281330412039c078837507c6115c11e8821071e094429b8af70739094610484ff05ca094222bc2090a5635542ea8af708ae1dfa073c20901ea2e6c32486630c8a1a84321864f01ce11e426d8cbc88f311e4410c26104be20bc41b8445071a3c5c0b6883906261754176438390be21b4426820b0116098413283dd01e204d41c188209077089426b81f50da920864078b9b0c86193c4158479871e01b411288a487070f74482408b84c211e467a838304c209943fd8821071e022c1ee80f3023a03c441d813503ea015c321864f00da0894597884488f320ac420889d06fe0d3423c89930fcd227644e8ccf0e96365440b489d913a2eba45acd2b0c8522761c7889d1826190c3278033004609840348cdb026a32946678d951169304e7008bc383da288256ac26304be120c0d5420b8416217a567c26104ca18dc4554ab184c6097c60b4a2183a23bfa436c85f04c609946fd886c93270da444f490d86fe3c82436c86d120f0d9443a490587062cba47cc385169521c61d58caa90db33e43f347818236022a3a5c26304ca324a33dc3e3182518de1f180f08b47047404543af8ace168a14fc7510e960b1c3aa40df81be028a045c3dd1c8d004623d801101160a7c1d7897309a233e431b8b9d120a2edc6f288f88c6f0e342ff8b9d1549107e5868d02875f0a7c045801108f625cc2688cf9075e241c6eb86a10c8a2e7448280fd0cf6103a1d7c38d0bfe00745ce83af15610a7e2da829e880b0da456c429f853e10121d6c1f900ad0a7e2da8011011618dc5ce8cf9053e0eb420f88c2875b00e41af84871b562e7467c8dcd0d4e1b5c1cf821716e202f422a83c9076e0d3c5a484b9097603cc3c08041075918de2da8b9d19f221b4799863690db00e41af84871b562e7467c8e651b9a1a8435386450dae316c1cf80f3042e2d245b883b71b751dce0068d888c6f33e431b408b811611ec54d408b81163c7a19fc46907560d3a077c07d057e03ba045c08b12f90c4607f8f0881170044045803900fa05545e98ca5003603cc15b818719c9022e008801d10da022c67c80390a0a01f400d833f06c20c44542811516922d8472a4311803a3b6a045c011003a21b422a8f2b150a03ec0298f2b150a141432586490d9a1ac40458f050ee600e41af8499175e2804188486d90da3b14367486d98b211a42688f2c8ef318e431a85930bee0a5a3b9cacf1b8e2b52045c2011df1004623d8cf90116240c23d808b0022)))) (q (q (ReplayFast.packedGroup 6 0x9463a5882706c620ca033c52f0f8a14b45ed820b0f8e094442c880b11361f8c414801d179e192c32186cd0cee193c310836f17960e6464785c11122223454287c31c66090c03383fd062604d4226812903050946407885f04a220dc00e83651062209a41bc7d10fc200ac41b4251974e008c41b8251071e20aa128cbcf0c86193c12848378fa20e3c10d8ddf0c4219440028e1090630e3c310482f871e007431047c783b61f1c4434807900e0d943e747c7920e1f9a3e2c1d915611f0e10d88288f1732541bb84e306960d341d08c48896b28d425a8a328aa7154c1df457d89aa15f232dc0210cb50c0e181830108c91e1e0e887868f1307143734787982a012a052c0a513fd196e08185030cb6024a37bc6f705f51cde54681ef12cd1cce39b84b30e6512d621d8437145d128e25384a309691e0e3c88a468ecb0dd4217453780e208d2295c5370a551b9e0c681a6896f0e6c26886e6895f12dc39584af0ec912de3e384b10f1512d625b84a9096a12cc3c444b7896e12b42588786896f1e0c25b87c28f8320bc3e084ad0f8920be25484b30f8d208e0108d8e9043138c1bd433187020cc240fcb1708fe07641a7801719fa06a240dc38f1c59205e1bf8a8c902b193c3428069079e3602409cb1319b51ff60098d18855f00b461880490096136c05982ae8ff716c42fe47f984e6378a3f8cc6b19da15742bd81aa8fdf107c02b47eb86ee3522198c3311b5d1ebe1de876e8f4f1e9c16387ae86b3097400d8359017e0f320abc3e31a8a33cc0ab8df31a491f7e1db83bd09f905260a4814f1ce11f666e98dcc8fab2ffc27b47cd846601da3e4c3e707ca3122151c25f05460a5a3dac0c31d311ec666d8d3b1bad071e07e80f5141506e60e381b882e305c473c479182be3992113ca01044d1ba61a08cbe8ad30e6c3744407889a101a184c07d0611021e2b480868f030f7c67844fb829e3aa21d3c20709f502e605c83a687fb01bc42443f987fa0fe2064c12101911dfe66e8ba28eb707cc64546718ce209023a7c47f03b20d3c0d68cfd00991d261a5834d0aee0efa073c38901ce1baa3a3c3dd07762f5c5ac817518d9101e1eb84068e870e643278685001a336a39fcc311ac62e5a39ec4d1072e142a39dc3411d211ce6000800516291cc601981d908fe0134397cc8d069d0fce1f984288e3b00cc58b47158d0208d2384c4d11b05152e2ac854b077d1bee1cd8d1a8dcf07e476546e59b22328a0c9c0330036064c02646df82062ccc63946b99cce192a33fc75b0f921ae4308867e8d7318243da467f8c2e1f3231ec2890ab60f22231c517036e118a077c3e701dd18de07a8b6d17350b6616c8e1e8c5711a43b7462782022e52311c5250a3e17cc2a0462183fe086c755461f87420d7230ece0f1ad117b626f8b4688bf00cc1af845f009504ae095805c806f390c0aa867b006e08dc03a45eb82aa10ba2edc44f18cd169e6d785a3980a13da2cfc4451bea1a843578b2518e1162e0ff8e010c96192436686b1191e0dc4610457d83e6086c6478e571c6511960168076836b06d423284a28abf015c32586490d9a1ac463784f085b304bc03e82d919e90a6e1dd8c3e84db15bc68540878536021c1364557887a14aa059c0b1016601c229bc53715be10dc5644537887210f455f452b95ce2b042218ad68a5339d4328452787ae1b9227bc37d1aa5136e039830d00e112fe2238eb488f30094706445783e23802224c45708920da43f3444988ae1124143828504f60a244c987ee88af112476a8d95113d11260e98ab0885300e41af411f8702047a1f9c4871ca10fbe0028b26875f0e3c5bd420987c609841328208870734ec689433d844a01aa030c12500c10bb61c0810d00b9082e65888a28413051407840df86d2205a045c4371c3501be5d7820b011601bc72687f100720d94440408b80de3934045845703fe09ec144825f04ca0824350864500ae34d45e780f301be1f52104c06f04120ba601c8bae841301bc1308209108e375c33d887c841301bc1c4847906ca0e743ec844515a61faa037c82b0116086c0374165871e082437f806d0c96191433b86a1048605941ce42098ca2194c32786450cee1a7c02b824302ce0e72037c20b0412022c03781f305cb07c440d406f8412022c11f820b050e0a1411a872f042a0b1412f87390e8201bc172860705d21cfc31586270e861d142af829d0b4e19f4373857c85d30bb4162808b047e1cbc130873b04be1ce413d8445087e0ba439e82e30c461d143a383af0dbe0bea174c2ed0ce2193c33986450412059c0b280571b321fe2172c06f05da19cc322808b047e0a1c142823504f60cf439e82e905c90bb6338864f0ce6191410487fd0dfe208a174c20901160c640b38057103d01be045823f04120a1c14282350e82082c3978215048609040dd806f05ca0ba471984450b4622ca174c08b047e082c2a08287050a08d4131825f10a6186c3a184bf03510b96105808b05ca0c6442882d710450b96105808b117620e416bc38f1a5a0e72037c08b047e082c1048287050a08d412f87390e5e085416287410262090c172850504c21cec17982410c0e14b403781bf05d20b5c39f86210c56189c3a387430e8a167c2f585a70cfe1bf2174c7d906c61d2c42342d78c0e141404582610e76090c17982c50e5e097c39c82850512) (q (ReplayFast.packedGroup 6 0xd8c5048a811962153c0b2419380a623ec54586bb0ab5042e5428a3700a623ec4358869005e042c4e186bb1c76358c6658a090d262a2421b8ddc8217014c51b88fb02162824281864303261c7454041938c9e014c47d866f026a11ba085ca371a822a2402988fb019e042c03e80a303263b5c22e8a8082cb2a341a98a5700a623ec4b6838f1a6a192c32286cd0cee1b5c350839d07fa2a2c1b58d5f0d2e2a3c34882210ad21c240b282430262182c6ac44f992da0e3c24e8a5706c62a045ce8a870a9e13e432286a11bea376451b8d411511153e0ff854e87fb25b41b18a8114ae0e3c546857107fa28222b8c38f12da295c54681ff09f21914350839d0c9619dc02988fb173a2a1c2228a37019e3b940dd8df689f313e469a8057146e282407e8b9d150d127624e855b86c62a022a7ccb1151914ce07a8c4489f3014c47d803309f225b41c0811f16aa36bc30f874889f3014c47d8033093a295c6588a8d03fe34d45f48a08893b014c76a88fa80a712740298bdb12d9014e029849d86d22a2a029cad310d621a4543836506d22a045458053093a192c32186450dae193c35084f90a9e2a3429989c3071e0094034806b026a085c2ad8a8f0a5e1e2c62a455b8a66270c1c7886b10d213446e681cd1bb210d45488a890a720f8c6ba8c9d085e0f141e181cb0bce17c42848c491885153e1b48ccf151513e654384f91412040c028803f146e04cc06c8cd489f32a1c1b28a8106d22a2c029849d0c8a1a84435886909f228dc2228dcd151e14bc2fa845b0ebd13e61b28a8106d22a2c6678a8d093a192c36b84f9138614ce21481db090e3aec54744f986d22a2c24e86430c9e21ac434838f004a01a409a8c7f06ea1f241a6449d803a333c7618a8c80a70da45458a87003a295c0298a891bb21a843228ccf1b7a2a32029c3651502295c1b48a8b150e014c4e1838f004a17fc51b849d0c86191432786a1165601a41ce8a8f026a110c24a8c81152112762818d411411014e1b28a8106d22a2c543801d10d621a401c842903b635742438a8f042e1274029850301e62f4c504449d871a192c32286d70d42142c1cf81cd099e2a34548853309f111be1b18a8b08de207c61b446f85da25b4015838f14ae11745448d4107c628242818ddd0c86110c3278a911656174c547445d86c62a2c52b8ca70c9e1a7c6ec844995a62a1a201cc0b073910061e18360807b00f424e835e85f339a46e540db84421b1436786cd05f21b4433c86a70ad2090c3098dcc815f02bc06d43fb8182196a1fcc4d503ee309a1f7c40107f6100c5c042f787720fe20dcc1f107de372a040c0811529031e11781b90a5e074c62b807504a6005c66240ad815a1164229815f07d2031a0b0c16105ed0c161828c28861b0c34735426b8ace0b4c135441f8ade1662043c08716d6355a05fc0bf1b35106e1d08da0839b0e347144031875618aa017c1cd006200bc75041cd8092012c0e68b1086630e3c1c6893685cb0cd42ed428583a606b2130c26104ca0f8c6d6425f908e217a011c827050a097c01182e503f2219a172c28500a2008c0ff82e4850b082c12f802303da07cc0fb87ff14ae37a4037885884bf097c105802303da388c0fc857084bf097c105802303da288471181f90f9d097e1b4820b0046388c0fc880a8047221c224802284a30fac39d408d883e2f3a033c221073634ca011c887050a06ec033820b09ce14fc29e8eb109820764046802308521f9c5ed8a3904be082c27382510429097e1b2883c84a3082c26a806f024209442dd84ef0d9e3bac40340238416139c037854f0ab6097c132833115a62f6c1a78a39175e008c1df821509aa2e340518251018216ec27786c90c82010c00e880e86631fd43ee87d104420cc4338408d810a0a14033820b09ce14f4260854f0ab62b4c04643fd8042188217cc38d09a21b14368857f0d9e19e432782210ad22cac036824302620be43b9841b0d0616946e443319a5e082a175c45d0d821af4237428580ce082c2738ab10a790946130825f065a0bba06fc4d5176d019e06f8b5100ce388c06f406781be019c128828511290b1e58f8b851bbd094612880df058e0a143f142c781be094403382eb0a8209ec14381e304c2097c0df87230e4a1c9c1b4820d150a0b1c16587290c521cb2175c859050b0bb40374251908a037c12887c500ca08fc143828504f60e045a78235160e067c1a5804f066220a403783fd066e1f0c1758a849053153c2ad8b55077d1f161c08df284a3037c03382511c9a20a2128c06f17d6094206fc7c5105620dc407821b105e037c4378ca70ca21914336820b198e36f206fc74b01bd20be10d820b071e13543108005000207943f6cb0f1b3d037e03380df041620dc3e280670fda22543e18b3d0fc51fb603387c5106e20e43f6882f106520e603387c5106e09ec143823f03c60da43e88839108120de0338845106e216443283690fb920de42280670a6220dc06fc80b01be1f3a41bc20b0892226c3f184d5003a2f3c41b8bb8908b019c42288478892221a422c85910ca1d2c1b1885490832c7c36286cf0c9e19ac32687391b7920e62348e72906f192c2e086cd150a13b410184691471209e273820a8fc333dc12047c580ce39343e282e9104e1f841b187e2904f0d9c1b4886e8f8f397459e47c58fda22541b282e910fd) (ReplayFast.packedGroup 6 0x2b741f88bdb14ed0fc61c080cb17b62bd46eb86a71be619dc7408a92846f3b043534037846e1a244c780cb002200da135c02d0129024632b866d09b2001404842378d12261c1b282371962267a11bc0cb088a01bc23f8cb11346231423d802d03b2259c1a7804d012a37341d580c112921a8435480f90d5e195c33284bf02de0fc41fb800307aa09aa0c6c18d046d1a261c087ff01962f6c1b28ad917b62d2c1c48d0d11ee167c6f988fe884f171421386888fff2f6c5a88ae88ffb333c4d047ed922e11ec4674249860609223f1c445011d07de26a81f70fb91f263e48df487bf111416b416b805a2f9c5ea8217026a09041ef816a8fbb17141c08daf069a0eac2348c2d06211a262e28bdc87a70f4c344462d8a5a29ca2e7c3ab0621136610e8d1886e713641b94501982a1d3a065c0cb147d0956101825489bf0df41038cab09060ecc26f85010b9e0f9a126c203049918960ef847f034e0d3c0d4820319f9174e2218e068a4f161c2c184c88977149c1a544a5879e174a177c1070211032e25d836311d202bc525409583b2013423f834f013a2e8404a83bd076e032c04f818d031e06b42528215098e132429f85830c5a1894177829684a313441c485711b7a2ee41288642815f11fc0ec8b171c620d3c5908ce7013e0a9405746c7964a347c58f8e89079e11a42dd8da307db0bdc5c042198d3e37620e6ceef0d8e0732084c66d164a3a2468f8d171ada0fb410c81088f9f2c846f347c98d8e0fe216ac3e305aa2f4208dc3850236020c66b47c39a262e141fc47b5805a349c60d4791989a0df42a7c34d069611dc1f782f70a9d12462e5869b076600645ff855d18921242291c5870a4515de6708432818f11fc063442b87ae10aa25dc365147d0f9e0d381ad031e15ec2ae41b3836612ec5af419780a623ea05dc3e7180102c62bb8c18812701f467980eb0612057422480b1017633340cb80a2811f257c4c682d7125d000e0498003011d1b0661c86c08f0f1e145af84ae84d70b4c1354779865a18e23a4c0fb0402015a211c0fd0845159e1408c0684d7159c1358d970b8d1cee0fd89728e5b292c21f8ac28e530fac34247258ac61c92393c5830b0a18c2148c2810522078a392c29d1b522cb21aac355154116462c8855c8e47007c3da471384021c4a2ccc1290b310b9629882e48217112c08545578c0e155a2d5c0210b5511d623a8cba874b026c52b41a5874a069238eced10ef11c4e0108bac8da3008475c45278896149a364c01f1c411b061c68f168023057c00845ab84023b622a8c5830aa10c061808f0284d70a6413544238276336220dc39508e10f862c3828f052616145de43df83760304023435f87c22082185c7910b550b061128d9882f70dd41ef874882eb033c066801506be11340bd8175089e1b2402586c106ea0ddc1bf82c1069e0e8c2a583bf1ad20c2c1838433083607645828b1d08450b0614782651ad2020c1608c6a86bf0994067835f069a0d2c36483b907460f5c5a38bc508c2044427c435f802a033c1ba837d0da2053c5fb842d01720d7c025845f069e152c0ec8b048da32f1c1328015019a39c402546c184ca005406780cd01aa11340258b0b0d821b241ba8433177e02e2364c34d069615dc1d183be8d830334132801500961614738454d8a9a3c5235ec10f18211a5e087865f828a35a20e3c27f04ee378a07bc65f038e03ec07f80f712851a4e3ce87a10c1e1e5a348c5fb0a411a1e1168bc08d070e641e8875a8cbb36bc58383ab08d22ec41fa406783fe019c11080010cb9108e21185410a4119c64098b9a8cbf23cc0e38939020a255230fc93b01f225820e3c65f038e187c4b7465f91e6253a2f5c3e30bd5196e0fc8c1f1d8518ae53689e319f2244a186ca6f13ca33e448a40b585560c041868297016a10ca0bcc17917dd09261548249066d163e061858e896306bc25881c082130ae4084865f0d0d18a667780768c4314740db85208c3f03e407f893c8ba7135432586430c761ff434241b5836a006a2a1c5bf0886174a095c381025511c60ff821b0c421354002800103ca2c3c6ef446d88da150c23845ff98b22d646268712841f083c63045db871e35e22e9cbcb0ae116963dd87bd0c2e1eb22ccc4511c150bbe2ae82bd05dd12760fc849c8b2b11a4713840a8af30df41a583b307720d3401983db06b61d2c698855c8aeb2cfc2ca8da28ae335c46de447d86fa0d341a5847308fa0ecc61785d10815156e32784d10d0a0034595454f876613e66178d0e86b716242c3835a893b13545dc446f86fa0f641ed8c4906920ee41bc8cbb185d119e24d846688bb30bc1d98bff168d1126140827d02b90b661be83bb05b1109e1b884ea87fb15d413b4205851609f40f141a5884e36ea085c3d716cd026e542805311f6042c4b68c9b040a07443c38b21009e06942bc809a82172a1424e8a8b021611221b7c52f03be0c7c017436b89a20e3c0fc82250daa001400087ed1a2d064e0fc84f082cb07fc68186c50d9e193c3268b2b000236f2085ca85021605944e1819314ae1274545838f01fa11146678a8d1ae20eb20c9c38f088a0e7435086450a9e38020b2ca850216014c47d8cf914ae03f4222854f1c02192c32486450d9a1ac4350839d06da0dbc1f883ab0696361c40b410b82162a140288a8b0326270c24e84f914ae))) (q (ReplayFast.packedGroup 6 0x8441c8ad8857f0f5404a81ff00ae192c3668643057e3afc186802115a61ff41ea430d9d7e26a215fc09507120f540ff836306a6288c15f830d188e278c44f88a108d233243f78aea861b0f5418689e284a302541c4839d086a0f540ff825106fa11ee1ee8c4702221652128c09507aa0944186c02d1a7e2b643448ae084a30f5401081ff071227ac34482511c5227c44fb8c5113f10afe0ff80570c8a1a841ce80cb104e07fc02b812f8c961b347368c468143025425f83d4812b0f541a9820b196202540e880a1057e04bc23d42bf814202540e8823f19620afc01f83d510523cac18684b103da354402b44b188fe1402050c829012a2b4c65882bf07aa20dc56d8a251aa2140a04ac82915a632c415f8505041600dc1a9882903b211fc293834d069e0dd4258809519ce09cc1388cfd01420c2462044b1905232c415f83d50dee12c475f86670dd6205c32846f7996229ba333c9ad020627b2258c2bf007e0f541c483410827135c0f8821d00ae192c32186450cee1b5c31d86850d42090409882431ca214346b08dcd0962184c20986f70ccd109e0f88b88857f0f541a982bf19622144213874f025f074414d83bb019604bc07d8a8c8e9f0744105835308f721240af80fd147622c43a7442799622bbc21383d5057e32c4428837d03a20d4c42a80cb10b2040454683dd1d8e11ec12548599962289242accb107aa214407a8a24884f214465883d506a6109c42a8afa884f0d4c1ea82bf1962214442c80cb141e07441018e370a5e109a42cc0fd01ea28a2428ccb110a22bba097c203025d214642c8cb110a1216615f835310b22194065886983a23c2a432c859057e082c65881d1047e00fc1ea842708fe1a3c795852f069a149c1a78a8d06ee0c3456d83ab18ee07d40158d0900ae2b8c32185f90c9e352c2904859857e32c41a9885901960dbc2134859857e32c40e8823f007e0f541c4815f10b211fc297834d099a0d3c1ba826d07560c345128adb005634240108ae319b204d4671485999620f541c4836315f23ca451548499e16032a15fccb114de21644248cb107aa0d4c15f8ad310ca0b6454680fb0e8e032a432c02b07aa0e241b1886b14550afe42c8cb107aa21a4436827310ca0afa436ca8d020e2b6a15fc2bf07aa0d4c07e83a9019521a642c8849005632c41ea838910d228a4435c0211bbe2c4c6e5486987aa040c512485999622164537486788fe076455d826a90cb11fc0ec8ce7009521661ea8c0d109321244294855820603f40838a2d01960ea4546485399622bba428cad3084d210e4d688431991212665888491051213e1398ce7162d212623f81d90a4e082c15789e4905332c421347f181de31dc71e45e58042372a1d4c0cf1ca90afe1b18af880330f741be8203023a3bf42f280ed08ee006404182bf0fe104be6f3812f04e63b82075c3dd023a2d1c2708bff08ba020c1d48d0501d51d3e6d88e3d01de33a2275c5c308d613aa312c4371dc50f5642483d5006e0d9445f80179646005c3128c3687ab21241ea8ad3006e257c01b8987109e20a41f5874e909f00dc1b28ebf117d213608782bf01d9212601b836313151ba61d98caa87ab0d8c66786e886e70f541b9462f922e33e44f3459b8bde18bc31a83330b351246228837d02220f746a7840b0b321242422c4530ebd21060fc8e00907b110c2ed483986fa0154325864315d22284366864f188e3c1c1a5846915c2168c7694837847e20ce01f830c905f3c5c490436f8a5e08fc12f81df09960dba414c0371319209e2228ad890432b7421b8ae4881f103c71c481f86ca23d2017c02d005d205e322866d0371204e222880781fa381a017c4db005d1ffe2bd83be8ffb333c1c4834113be279439485708eb737644ef474f806e24ba394c4d50e5208ea374c03713151a2621b83891bb9143e6488bf4897f0e2423840379a2a00da23dc50f06f50fae0f9802b09aa0e243ad82d7194e0fac5c3442786c62ba201bc05106a60bb41b1803688070f4421b8c091bb10fde08285c507a219721f8c445019505ae4f58cf91239017602e805f01e607b40b541f7886e2782048c5c51dbe398201bc037012207dc057898a84d7333c10a874e83ef00dc0488365117d024671180cb012211143ff838907022c1c23481f71b8a37cc52b416b8d521994353867702d502463ff8389012200ac5ed8b0708d20b1c7118a76812301bc1b28bdb123a27ac45782ae806f032c01b809107e224bc4c3898f088a09aa1f8c0cb17b60fc456c844504d60e041c48df31532167c7118a7e87e30e041c489eb088a37d43508df30d5e2c944e28383884e00c4188426b87063732048c0370122039e658898c8123032c0488bdb19622bfc4fa80e71c4629f2048cb5115b500de1c48341019601bc01b83f107ee111425f8365080611ec6e686a10d3e3404273899912c6230c23f802d04d607641a7804d128a0eac06080908807139c22289a1133a231c23f83d119f209ac1a7894b075603e420144bf81960fdc222803707e21a2425f8999199e266a344c7fd13450fde01b898707e30e241a080cb07e211141fb868909a23734350840f1c460e04535859f1be62a22344c0cb07e20fdc711838107122f6c53f859f1be62a621fbc0cb07e211141fb8bdb16a22bf425fcdcd07a21ba435043f797b62d4457f43f19c46) (q (ReplayFast.packedGroup 6 0xe644e34235851e08d429141d799721be40eb81ac8133369c04c87fe8323032c51e40b7829a0f2a059c02d00e2136c1408295016602dc0c88c408147369c051408b94b2256c0458a5c86030c0452b81f112d50c0639d81f512b50ad6180841284df00cc186803d1622013206ac1d504de0c9406a82b48c1b055416a458d8f7616343de45d18dba2d340d644b5896a10fc53a45b98ece1dac30487688b2b1efc3de860d0f590656019830d009a0d740ca80bf1ce1163630487be8a77075415280468a4314843ab42cf859e1d32290c7670c221daa28fc0e50e3114063b487670c2e1d5a164c7510eaa0b243b043d582860f52265c73900a912fe2aa83c8896301f463c8c4e891b054c3e6430d8b12392a169c30d1ab90b2e16587a70f550b2e24682d305961ea2246c7a305921e92211c32f0ebd104e31082350a410fae3df87bb0c221eb21d8c3b11bc22fb21eacdd519ba0d721d2c5b905850d8e22288ea865f292421b8782861b144c21442f1888a3a1a177c2b70d2d0afe2228952857b00942114243888a090a14dc43d154d09ae21b83d118163762045ca5f0116280a127c38b071e27320a7c14f17ed092e0928a84848703f4700864b0c9219dc3318319048631ec0b641098e2a147a02fc38100be2f9c68e82310f69026e0cf8c02806f0a2c5af868080070d9400140178dd2083a001c0030496243c00b829b000600dc11f809b049e042479583a50f86245a127c09b00060a6c1ea838906820afc32586430c8a1b3435082bd0e523772084c09b002e0a6c1b1800307aa0dac491409b87aa00dc14d824f02123cac06f809a849f000c125810908fe0d3c01b852f03a61334136801700560a6c1ea83890682237c34485031bba13544888643086a205201bc0170536000c1f5881e802f000c1258017049e00dc084847f069a233c3f68375196900de001824b121e005c14d83d5103e00dc48b424f8006092c487800305360f5412782bf0c96190c32286cd0d42000c125801705360f541c4834104d618ba15ec26b11c9093e001824b002e0a6c1ea83890682093c32286a105e109ae3948dcc849f000c14d83d504d6239446e803789aa2edc01b424b95a61bc200bc29b00060e241a9824f121e005c11f825f021211fc34781d30a5e3cac1a6834f099623ec467837718ee0cbc117824b09aa14842c680cb0d42396c17740178006243c127829b00060f541c4834106a6005c350810908fe0d3440f88cf06ea38a426a82f108ae103c48c80cb17fa2442084c0030de1005e042829b00060f541c483410c8a207c6de81ff002e115c002810900ad093e00182bd049e031c37842ef8bf220ba15ec2ef06820e241ea800305360af4350890f07aa0d041c4829b05e3192c36686430e520e72177c29b00060f5415fc26b11bd0af632281f91d8609ac02b800511ba238475982ee853732c4001891484d70084761424f8006233a125c64507aa0d4c42080cb038305045f8416b80fa08fc12f820304e61fc475384771ac9028610181d3049d00de1ea81ff06c60e241a088170826087433986a10da630f41cf82410262090c6e6848d0382059c30986691ab1005e0ff864500ae34d43a482cc800700dc00b8002812b17442ae8297057a0bc201bc00303a20f541a98037012a02841b1816b01960a6c545810715b105ae07e80fb173a2a4a050c0950006074410187ce812b00dc04a84e707aa0d4c050816b06c6092c0658a97057e12c469a424b81ea03ec506416b814200dc0018cf907aa0d8c78989aa8143000c04a83d507120d4c050836303f213540b580cb01d6085c36a8021144505ae1b1803707aa03d451140eb83a2092a050c003040600dc11f825f19f2074404a84e7007e0f541a98363135620d408180f502d60f7400c80cb189a0df42cc81451c6e03ac29d4037800607441a980a1109202841b183d5071200dc5c4830c806f00dc1b1809509ce2a5c1ea4037806e028404a83d507120d040fc84d500ae190c32786850cde0f3c09a8f00814300dc13583630142025427383d5152e015c258c6430c9e2c6410b800303a202541ea836b09aa2a2c5118aeb18ea1c4c576426b806e028400181d107aa092c10b83631632194451186451c55028601b83d5012a07e41b18a2300420f5425885da806f000c11f84be8007000c050803708fe0d3c0ec850104d6339c04f8e308a0311fc0ec884e897f00fc25f425188aa1c5a050c501006e0254273825103b2000c05080cf009a11fc60a8e6f1b4906c6139812101450286050825108fe07642938ad307120f5404a81ff06a6032c5c4806f0362277a2a2c07d1d4e1fc2128c25100060d8c186cb9d15b109461ea809500060e24238835307120f5404a81ff1712032c1b18e3b13c5000e1ea800304a21514569830d020629a22a2c2510a010c365038251800602541ea838904a22b4c18681031d7e0eb623889de861b0284186825187aa02541c483ad08e20f5404a81ff057e34d4325864506c61b343508250859b07fc3228055000a19b45928e891ada0b3408443ad80060f541a980cb01ea0afe1b18a228573151415c40038b2a11fc1a783ab03b202541ea83ad057e2c5c718864719ce030432c826700050afe15f8a068b2b0afc280c36314d912fe1b1862a857f0f5460682be8963025427383d506a6032c03784451446) (ReplayFast.packedGroup 6 0xda4576412f825e009c17f8003056a25cc0018903071600742b884370ee10ad623f8ad3028e0d3c3148701056a261c4c784d1081d0ad6380815f071607fc15a831b073a15c435082cd804219141668056863710dc48742b58716034400e86450ae2208435080670eb504be013812f00063634554412f804e0ad409788bf1e4a04be18d81ff08a21f9c3f485ff11be04bc69a431b825e034215ac02705fe0e2c15a8435073a0bd418d88c1132a06fc353867703e634b41208e5d12610c6e1c58435073a1a841e887011a3d0bd61c5839d0d4219140ff8d3500ae057c17a8dbc856b009c15a82fe85eb001c16642b5856a10dc3af42b5880a243a0d1c9eb06d223420a1c3a11af9009e0138ac48213041c0818a8d0752287a013c1a3004e2d540a189090346009c17f811f17d60ad47528a8502120fdc55f42b5943606144d3419b846a15745ff85ef0b5a0ad431a4027804e050c0cd868885773674196819d88a23b441ec419b85fe009c0d1819b057606744058985101a0f620cec69114020ba41ec8ac883370bfc01381a30286066c0ce82bb984a2a120cec1f3158624240df82c502be0aec39a872b033a067c3a6876308d60bd449680250de10bd659c8b3d05320bd418d42bb92122b0c3e3897c8153097474d80a88337009c3448143804e050c01981f303360d3c1ae825d16c23b942618b030f321e742598ac2833700cc1ae803304ba2c24631414383460bb40a140bf878e0f343b78199017d02ae0838b30810f0f340558f1104ba0f1c1e080bf033606640f985330f1a021c3bb42a788a2175c3bc41438346009c2568143069e1b646d282a70575050e17f8027034612b40a1848512fa2d0c56184af0b0e127c1c48690895b130c3088f11019e0d541a78c470a962da43e08ac286ab130c0cf81b303e61e6c3ce8795095a0d52308c4c30c220d3c6238ac312fa1f040ff8b690a963c340ce87328c23130c0cf81b3158625f40ff86110f351b6670482bb8f0a2b0a0a1c6dd0db103b60a182bb01d91bee01586f192fe1a0c496468f8de225fa248c68f127d0c0e1c0834d169e067c631409b969e026c5834179860605e20d1c1a305fe345424846e5869e318c0cf87348d13363456141a38d12068c4be81ff0776290450c80f507ba1b9437cc469188d1b965ca84cf168d1b66348897c834725f43448027034514ce3c987b90332397a0d1c1ff1b4611a452085331432313459b8b430e6a1d9c0d187250e991a2624882fe8c732c0c611449188aa1a243af424b87a203f421d8b30804f2f6c0134185804a1a0a084c1ed03fa092c5c9402792fa061417f863902120df437c849101a2190c327864b0dae19dc01344118852121c36c410981a2190c37c841102121b92208c64f0822320c4eb46f981a2192c36b842903b6121c56386d9807233dc39e46398db22422248c62906951046268870116dd06164be86d9082224240c2837d01a2192c3668ac908a212445fd87088923221c6268490830b1b6448480d10c862a6c37c82fe81bb1144094832d0bae3b340c286390566037237cce8b157d1bc623889d688231b6417f8a410de22e7422a84110ebd1bc606c8ad308aa104438786eb9d2e242236ccbdb0db11a3e34789a68dcb1a3c4ed46dd805a012236cc2ff12fa3afc3484027910a22244ea8027158d0a3e147847089232b244458491158d1a464ea868f873211c2344c41114810bfe53582ff0d121a3c560446797fe119a347c36912211a265608689169e0e040018aa718c6067c1a6468995822b8c34489e1071e11c44c4468980061aec55346859a2a09e2337cb091dc90bfe17f8ae08cd30e3c238465588be311a31ec03319322e746dc42ff94d62f6c17f4629892a1b9464a442381c202c217fcae308462b0417f814713c226240338ae50213125464a803d06b618f43c58108828f076c6d58a010c7a11fc1a783a107920a0414681471a2218a2033c067037608840ff816508d2131c243839f0da61b6432286550dfd199e12784711399108e2118ac08ad308841cf42ff95a60bfa211c003154d0bfe560827988aa108a0d7c6cd1b162cc2013c1ff09a208841cd816500ce2cac2b486eb0df604c428581af18d2009c17f82788cc7030c388465b807a04221ecc5d7189a0df41968599081211441ed83d9185e18e4635818f054e2d6c0d443599bda0d621f6c37d1126224420d8a9f0af20fb41a545e38bc62d7462545ed83fe1354744821b1cf62ee20d8c0cf036113f611f825f040e31341bf84830dd213f22cac46f0a9317b448642ad8c0e1ef42a485950c120ab43dd462f88b2152630387bf1d1a2de42a445958c0e16542a4c5490b49180e22986928bfb08740f8881717c916ce3fd85fd0b660dea187c8170da5052e301830f0296119219cc3030671186e08384028c2700941128d9e8c2312b43ce429b80060a6a307c6110f1d0fae1f5860f0c36184c3e5460f87d61edc30787b281db043c076462b993e0db42e9459782ee394a1d2c3a506f5152630185fd04fa15242cb46238242033c749462184661a422e8c03f1b190d8e1f483628ac7129c3c3411b87b2046a0bdc3d702f503162b180c48b1f2cfc2e8441188220c2a058c58901610e267268cc8849f0e241274497871a125a062c0c50b1d104e65886228797135432d4235852608d2147c24f153e))))) (q (q (q (ReplayFast.packedGroup 6 0xa40138a6e81bb06643b7402980520374013846d06661aec5ed849e8053037468a80271372049422a82ff004e03740148a31096a04ec6428b4f0e3e11240b887c51e32039452b829f07fa0b22014c12501ba009c17f885b10ae28bc53289b700521f145424029873210ec1e88dc700521ab42688742805304ec1e88dc701fe1ab435a864f0d6e1d0c3328cdb026e01b421084d302da00a46b382fd0629049606e802704be29cc17f8a63024a2fac09781c714d2114453889b9024e2e4c0f683811a9a0f745fc83b3027e16ec1e48e830d8a1b3432786a708f2373420b84150e0a36220e3ca69046a0af2097c1c70665049617f802701ba298c09781c7086e0aec5838daf08d20eac31482cd0b8a295c0928b9303da1f6453842cd886e18943588a710d4a373215dca63054f0da453641c7860623d2097c33314c5037606e846d004e04bc13c8b9d01b212cc388412f804e11b406e81c7066503be07e843f07162e24703840309d20b3206ec02712be12c423e812f004e097c5398419054e10242b785d7065a114431a872702520aec06e81831d9a29540778cf50b260ed43028ca319ba356c5b24419896211b417f812f004e106453444cb89aa0b34761441984be1064430807d18ca0322258c46d004e0cca23ec2ff08da04bc0138a7308fa257a256c00312b511f612f84ad065a175c393812908a211f415d44ad866600cc5f48a69083310dc1c58ddd140d02a6019827301520d72097c02714e60bfc20c8a63025e12c425644b3946223d40618a06896318f4199412f825e106453184ad95a6127e536836911e904be5318419025e0cce0018a5a82ff11443a3811102823a7c0bf818306662d8a20cc95f14c6295c20c8a6888db009c531446b87a210dc59a44198b8a186a208c4870851103e061870a881b08d40aece7104dd01ee5ab830900f605720cdc001165502ae0cd82d6812310dc047405d9c4a0eac0ec847f00062ad44bd843707a235fc50a80cf009a369460a827303da02ac546402781220174013829980062aaa048c09106060a621fbc033012e027433742bd9c9e13841c083dd00c63134600845d02350a660488bdb0531024604882bd00ba18f40978af085ef00e46bd8ead1d3a31e216cc4950cb50af60488ad30533009c02e8291922a09a61b48ae88123009c13c8091004e017410582ff131a2b6c21b838b03f70e746ee86a10c8a37f4546839d0d421aec0fd881702e71a7c32786a10cda19140b989fa83f70e7434f864f0d4219b4322803306ba09740d8884302e707c42654161803a0af2048c02700ba024417f838b073a1a843228161151a07ec6fe898c82c3009c17f838b00ba02441ce86a10d5e05841628adb0e02103c253847f0ec60d3c23683ab0d7e189437985a10aca171a0b0c02700ba024410582ff07160584546829902e60a441ce86a10d3e19143278dfd04d10a461c5839d0d42191416c8dfd118a267c40e81bf0e56081414884b085330174013816101220bfc546838b073a1a8435386450cee0a640fdc997123e07ec5e7429980722a346fe88c5133e06fc39b87e082c30244013805d05fe05cc0b0827884d325644628e17126905861c5839d0d3e1adc0b04173923e0da457c416182e60cb43ab815f07160f4416c81210e32021416282730e9a0a64134867d0d1a05846ac842085b326346ee88e306d228aa0b9cb0106d2249205fc1f113190246013805d05fe019e21b8ada80bb009c17f82f70122019c05f805d16aa032c001843f05b101765aa80cb1bae10fc1c0805c817f019c17b82ff004e09e46428b4f017e05ca1d6c5470aa505ce1c580030e021d740cd839d0ebe1a840b987210832347a17bc0910606019a16cc2d713910b36003840e8373000c0cdc4371549024603380270d0a019c5aa806707022f6401382ff03720e2c0cd40319d4600c404841b9886e101418d419b9a463712033c02703720774033819b004e071e31e82788373009c001819b00ce0bfc1c581c7019610fc6eb85710d42000401086450f621d240dc8279134a0b644e041b98196375c35086450e9207fc1c5843f0ae200840038b89000601bc01682cd05ee375c3508645071610fc2b8866d0042000c0ff84d51b8606e42348c59142d0bde336864507961b1c10b8522859b21ec50985451505071e0ff80670066012464686e483370bfc0138067038e066c0eec00312e5071e35d819b011e066c21b8991025e261a0cdc19b03fe057c1c581c7000607fc21a8437155e21d443b8aa506fa313456985ff142234d432586cd188e0d2c23483b309e6340c63585bb0b362ab20cdc1ff02be0e2c0cd81c7873a15c43508007059904be228812e83371aec1c58435086e0eb4097847113d104be1be834b0766311c23b8c4d173a1cc435d8033057608540e3874b033632a4773825d03ba19ba033c02700ce04bc45f895304f22e7406c8663128104be013806705fe04bc22c875f087e2942097c02700ce09e40ff873505fe04bc15a875f03fe0e2c15a839d0d42191402b80f30ae2008403782f7173a205c47242f787ba0df410a85d705b210343eb82f6878f2e7446f42b5887e23a2097c37d071600742b8836917b21cb2033c12f1322009c097800305fe246455780d1056a192c36b88a9114e0f1c4f4806715e60f663c58ef2878f10440ed8af2856b) (ReplayFast.packedGroup 6 0x1fc04380231abe02540b9cb7d01ca318c0aec1d500660d7412e830d007a0f54584834d069e0dd40a180e107920a342ec414b8066033c026830d06ba00f42278149078a1d94191834d06960fdc0c04137988e117c1be834b07660ee42bc8033010e008c1868c00824712f45df40e580660d741e2817b193a0392080c1b913c101fe03f8bdb199e219a03fc08700fe0226658853c80ff01fc04482ed03b9022603f82ed12f901fe0438cb1012a07c40448003024601fc14c8a81000604dc0808669134904de228837d00ae192c366847a8247000c09189c10cd22a32091c0031556000c17e82fe8113021c04a808900fe32c45628a8503e20144091810118a20b9a091c45106fa015c32586cd17f63a2203fc4510046033c62c83bb024601fc5ac87eb07b60f8463540e98b8a192c32486cd0d6203a473040899962014414f8a85010e025409b8ac313aa2a6c6288089158104de6588ac4824b0e2c0924117843a27da072c033061a0572051c0cf014502b61c78dd907a2156c34f409599621502044c3d1072a00ac0ff8107166a015c072864b0c86105c366869506ae12a475140879962021c5378087041604dc04a83030d7602240568b9d131a27941c781171ae217945124117806610f4571835d078a045c57784fb081902b604a8303010e1aec4f2898d026e021c04a808904162b6c1c7814b015a0e3c1ce86a10c8a1aec6fe8a8d02ee045c0b941778c0e107c019835d078a0c3435d803d081a0c9413e85fb0b3a14820a5c137010e02241058095015a07ec56d40ad88862b6a04ac089010e0a62044cac5010f0bb4156808710be02241be834b069a00cc64c8c6308be07141ae858916c213ec58840898112021c199408994c6021e156837d026e02242dd85c1010e00cc35d8c9918c60d341a580cd033e117c21d835d16c213ec5c5840d0252200a043c137011217042dd8087055a181c569857506fa071c0948b8b062a0c1430385b90a0218042cb4089810e04dc156860715a615d404486bb1996052c04a81dd03fe10543b44095811200b45d581370c0e332c0a582ad15a615d419c852081130ab41be808918c60d340cf81f30e6902262408087826e0ab43038ad30aea0df404385bb0b822a140948b8b062a0c14044802d029619fc18e817d02ee011c23281c50a6d02264be837d0b76170454281291716181c56985750ece185c30489d51d1e1a441f64087826e0ab43038ad30aea31341be83550252035404380330d763264631834d069603340e281a1033e2c2423b83b308be099411a8094810f0d5409b82ad081611244be86071996052c0168ad30aea1da4094815f03fe0b7c20183ff1b46021c3b382bb05c605f43be87930f1a1e543bb856101120a7405642bb8c0e332c0a582bb05b627f220ac73505c61482201c4030f2d102e09b82ad15a6181c2ba83550ed210d42248ccb02960fac17181f30d25052e2c2838902950d5615681370c0e1da462685df0b5e27f422443058c0e102c2d283050b190c562dd8607086a185430c860b08161ecc18287ca855b04dc1568355026e181c3b485e1062a00cc6318be909210c56156833306290d562df8a68862b298c156c1370c0e0d5420f84150b7616fc23682ad0d7611f2156c1370c0e107c20c83151996114c156858d0b0a0e2218ac003062911f64ef8669130d105609b860708fa10540198c6317d212443b44415826e181c1aa8419082a12060018480892300cc248834f090a2c241ae85dd04ba16bc34b44918ae603842ee4481939217b44b9447d826e181c2f081f30f3d0d5609b8edd026e1da4303841f03e6112435d802d19961b7471d804b0a56114c788879706aa2c0c1a783a31b6911b65a28cb9169a2cfc6d2444992fa17b44ea441f83b211fc71284cd1972107c6d2443b83fe1cd2210c92d12e21bec4c044198886066a20acccb1089100e17183ea87fb0ff463983ab0c960d3c3668469192d0ff608185bf18e61b4432483711dd1028e13980a285f30f4469086c51d110b9e2488a1c85bf181c17382df1df50aee30787a0826f0bb409b4175800627220a7c003139504de658817514de05d415d813712be29cc66589b90666217c019830d029e0b361b58a7082eb0b3415d813705f2082c14c8af100660d741e28bbf02f60c340a78c9d03c237b400d8e7102ea30ea17cc2bb026e0be40ee899107fa100c32a89868807332c49783fd177e121c4c785690da62c940c18e8512d90ff6019830d101e053a17cc2bb026e332c33489e9026e0aec166866919960ed41fe8bbf090e26a417c89e687fb00cc1868ccb1056053a17cc38d00420be21dac003199627220f0c49903c22c447724325864a0c7414b439980062aba18ac97505ff19a44e542fd8b8a37f40838bb70c9619241b886cd0d620fd419f8ea2859b350409b42bb85da0aea164c4930b210aee15d8a6283070cb42278182829f113c164803d019e2c440bd814e85770aec4be42c99abe17cc019844f1dca0d7401e856b078a0c8a15dcac9026e332c4ea82bb022e2b1a0c1c145021e060a15dcc51026d0a7e5668a65153a275c1ca868e838f000c540419b80062a920b8c003155905b60018aa8826f32c4014412f86fe0d2c1a6848102860efa092c38f1e1d045e110839b09ae07c440b86d50ca2066a072c8b500ad01ee08b807a8053)) (q (ReplayFast.packedGroup 6 0x5ce6f781498006042a050c1c1014104be711898e81433bdc0b8408b9c46022c09780a1131e214c0a4815d86d22baa0a4c01d07d2097c23f81d302e2149c0b0817d02ba05140a48af282c32f641bb847508fe074c2938e2504063cac1428c1501c20d742bd8c1882bb07e4572846b151d0526227853907c635d464e842f078a0f0c0e585f11892133416484c6821f05e40b040a19962000c050836915d2052455540a1811605dc00e802506d2043c0a4815d02e60074001838f09aa07e436a821701422a9c235819682bb007400181f9107a2aba087c01d004a0604298817315c210dc1e8815d003a0e3c26a81f91d861b5432182171de2148c545820302d6043c3818103144505ce1c784d503f23b0c36a8643042e193c66f8172830307e400e883d15d905f60fc883c82ef388c0bb416186b605820bbc36902ed05e62978c95092a0d6c1e283c30f16147434085f90396312426341778006262c0a48972810305141f18e1d179221340418c6b04060f8c07680811c3905ce298850e825f022c71180e513ce000c12f892f06d204bc4f189c9105a058629785f507b104be0978d41135105761008b34825f007400181030246278c09789c88247110c2df862a8117388c04580e5024604020a5c36915de333c5754123888a0e3c0b980e68117388c091815d149e1114012838f131e007404581611a8603f43248cd90d6204d45138ae507c63c0454785c50402052a0aec123071e388c0ae80cb07e207740b9c01d100d057612f8e23024605740b9817706d2292c0a4c52f029105de00e838f102505ce4a9825f06d211140bb881102e505de27383e90c0e16fc22d875f0ec214bc2f08947103205aa0aec00302ba032c045897282bb007c1c7815d0206140c04585d30c86193c5bd8369042e292c29785230bea29420aec953003e0e3c22280c301f20da41ad815d1e2e05ce4c585f513210576012869f0d461aa432786410cca367c021816f042e06ec18982530a5e262a0a4c49508fe074c26341239c46048c0a4414b86220cfc2af412f905a04ba0a4c9a9125e20b40b584d5176e065a097c5f513d1048e4f3812f010a139c1f481230266014c2e2871b0bc214c438c41238406048a097c10301f2249a091c085024626c406c840e824707e449741219956120c3ef410b99622aaa084ccb113a104066588a4c81cb32c44f240cd960e11cc6d78381192a18a41af80b081570e343e440a987a21d0a051c4d1176d024600e8d8f00a5022e28186451035011e016824902f2011a044ce8504421b3c33c8c1c80ff181c296802880e700b40aa8f1b171e0634232406787c6187202ec06715a600be03380cd00fe3a9402e802f095a2572017c05d00ce033403f8ea503ba019c03f805d005e332c6678ea5130625fc49681f309aa01cc4c28c8f0d8a19ac17786ee80e701fc0c1802e80bb01cc033847f00fe0764048805d005e333c5338a65140a13540fc86d1030629ca039c05d00e5021e0018ddd140501ce03380cd066501760178067019a333c0b9805d00ce033454d405d805e01fc0c1807f1d4a019c66781d908fe07c40178ccb019a0a7c048808b00e500be03380cd199e01fc7528087005e028c02e895f000625dc49580ab12f50176051807f00ce076423f80911c4a0eac0668ea50112021c033802f019a028c127807f03b211fc048800300ba04044e58ddd134901760518067199e01743348ae280bb028c03380cd199e01fc75281a100b9028e03f8067010e00bc0668ccf1d4a028c4ae84211305028e03f8ea500ce333c043802f019a0a7c531817d01162752048c1210145022e1ca8108805f008c016802e80e7269c4ec89d707fa2772033ccb100ce021c04a807f00e614f2033c0a900ce042c03f8ea503ba04bc043807f1d4a042c03380a9011602540ee802301ca14f2045c0a900ce042c03f8ea501161aec097898701222622054c07f0242033c0438095065a008c054844f0302022c0198ee5061a0522054c07f024202a4045c10b00fe3a9403381dc8113000c0454067810e0224043809500fe008c039814b010e01fc04a807300ce0ccc0854073865a008c1be85d708121664228837907b605740168389024601ca0aec3b302ed019e043809500fe008c033814b977e14440a5803306ba09740d8815d033d019e08580031d7a042c658806702e70a6433483b480cf042c65881730006093c0dc8ab5157228540338ddc8373042c0018667034306e417a4173875201fa085c0870112042c03f8ea502e625c40438095038a008c5df851102960682085c17302161aec54d410b8216298a0e2c37d0af21662085c087011205cc043809500fe32c40e2837d0b32042c2bc817c838b021c04a8c510389052e0a580e4838b05cc043807f004606861d48a9b00660d740ae825d033f3194137417d938e0a3c551417382e601fc752897c82170df4085417b9a42190c656417787c231ac623417394c635cc0b9410988e20424606417399622b1420d89d480970f745a3402f9c76012c260834f075a00ba09bc00312e901fe6b9807e8247160c28a407f80fe033409b8122819b333c6af80cc8247021c0448087012a01fc011817280ff01fc1998a6300ff01fc09b807f02ee32c4066c087004614f429f81231dca03345df8587097207841a6834f06ea35f464e8b6082ef) (q (ReplayFast.packedGroup 6 0x83c13b413b839e137a092ca0108de16542148dab168e124c092813a826f293431b8a24824b28042378b470852124c24c8dab0b2a04945ce837d078a13942d6898d026e2bbc00e8a4d144a2bc407a86c0826f14e422583210e39012e07b825f15a6012c195815d02aa0f5c00e8b71042e39fc24b404b82c2263c27381370072089c6ae86db050205ac1b08463009505ae0d2858082c3263c6d98136827713942aa8168826f00444a941258852124c500846f168e36ac6d98227050212fc27240f781ee10146678ada81ef2b744c3801d1aba085c761813b0c9501a6033806901ee05d40b98003032e000c1b48ad312f103de09b8e49003a000c55b89cb06d6135c1128369156a1b5455982070906074c1bf81f5074e1aac29a86e7150617540eb84dd098901a6092806704be01a407b89df03020f5c1ad854913c903de033812500d203dc5698cb1052103de034825f071e10140b08ccf01ed01a6034818d13bd01a60bc825f02d605f41b5815d07ae0df4012838f06b607e45e786430c8a193c35083af00d2085c09a8a4f1e2e2bcc1bd844b17c217c42fb8183172105f61b5815d07ae11345e2837d004a0e3c0fc8bcf0c86193c034813517c610b41e1837b0b6231241a6416b82d605e60bc8986824b019c09281dd02fa05d4001819786d62ab20bec19b02e734e414c412580ce097c092817302fa06361b48ad313c505f60be817306d62b4c0ae417d82e605e65698f2482e7261c4ef816b86d62b7207bc0f7151904960928cb102d60da40b08af8824b04946588a8d01ee05ae1be814b97b20a4207bcafb132e27b400e883a81171d941a6406780ce022c47a40b79c3a02da045c0670666019c04580f703b60a9a091c18d19da31ac1de846718ed04561b085130ebd037612e83c900360e8406e40f7854e2f6c153816b199e10a42438dab07d2357436d8217017a16d408a812302e603dc0a541738362048c079814a82d70a9c01c8d3f028d052e35086a70c8a1b5c62d8969073e259a091cdd914d504561f484b5022a115406c84b30e1d048600e8d8e8117019c090808b04be0334153412180ce26e4033808b02422c1c2348b4f03da29c45378d0302e61b12090cb510117097c090808b1962257c00e814b137e20944d780fd024629cc1b489bd02a312543c5852d0a3a17cc014414b871e00744098a308243097c0458cb10242257c00e89b902a229ec431814b0f1607e416c883d0c59054600e8cb118a229cc0be8a6e82970da453c41219962097c1c5843707a2052c0b5802502a2325424a835b07821e2c090821882d7071c4df4151838e0da453e414b87a210dc1c5825f100224a40128dd90d3e054464a84950f16052a0a8c36912c9052e1e081218c9e1adc035841d042e39f2045ccb112be26e41668a6e80cf022c03380808123193c04841078d8a08ea040c0031205019e711808b010237bc12f808b0102019c2da8081122e3bdc0838915002223a2083cef7022a22fc0a583e91d66040c46d4067922e3bdc1f4810702a204840aa8b7100ce08ac79181c082a3004447388bd1046236a090cef702a2041e01c8e431dee048400888e7117a23b40838d8f000e30d2090cef7071a048454688c511de07d45c4412180722804722837f1402081c241812104e2091a09dc6d708220e7a040c081119e1f141c782ed014607141ce86a1164a0fe447d4081827606e46588081117e072c0bc816b1196080c0fc873517123804298836d0c9223643588c2082d70e3c0fc8b890fb6080c0b5873511b614c41b18ddc82f323541c7819702f1072e45f81b911ae23c41c787f71e5205ac472408184be06e465888bf0102245448881c79bb21a8432284ca837332c447d88bf01be245209dce230371024609d8091015106e60dc88be838b111447441b9996224541b588ce834310dc48841978fe605aa0a8c3e901ee04cc0a8417991de3ca4471415187d20bc4128414b922221c413540a399622452048c5071b31022e711808b0122052c12f81790145045636d811502a2065a051c1a100223bdc051419797a606c46d540a3832e028c4a941a183423bdc1f480f702661b6c0aa81b883830b0c2db83a483730cbc12841b196920edc1e441a1807228040d08dab1c4a0edc72185a90791068601c8a011c8a09c40e78ceb0521067e1c689b1088a37d435086af164a0e0c4e140919c4602420c1c539078a0f0c0e58c49098e094c24c8320812305e40c18091125e067c0cb8b2507f1067e3288612831b0edc3c0418381ce05e4072801d071a135c11286d503ea065a0bcc14b06a6060c0bc8f2506d213441c6801d03f23b0c5dc81cd0c96190c32285c30b7a1b3436b863b0d4215fc12d839d1bb21ca40098345068607943b6868b0d32088c37e86c305f6123c284418382f232c4134418186d2278a0bcc14b04be0fa40b0414b86ca052a05bc14d00e200540ac83e30cf617643768555016d052e0a580a1029200746c78197000618fc2218c87155d05ce32786128297388c4b9412f86d62722050c00306d22aa2045c08b02e605e4097836915d602840a5825f149e350c32486b1088a0fa40b08e250b9e065a0bcc17102e7022c6f7817302ef388c0ee417381160284065800302e6007407e812306d203bc1178aa7155e2aa40aa83e3178217cc23f807708660ddc01a8b7f0691) (ReplayFast.packedGroup 6 0x5aa033cb0708d200ec02580a3122204ec1c58dc48083010401d88bf140200e45d780670b4e02b403340bd807605e2056c039175e0e0450080f702d1022e01d891680cf129c033405397b60caa020c03b117e00ec5ed8912807702b41b4804100a6028c025801d007620c40c040419402010402982e90f22028c05e804a8083014c02080c50146012c06886450d42192c366801d007610142a18dd9163e2bb457084690be60534227808a818b028c0258053017b034432586d7007606340ae405380a600ec7924041817a31341be806f00a600ec02580a309ce3c94623834b008222842348477076606040b2855d0176057205ec06f00a600ec02580a309ce0104029803b0096028c05e801d132a255c1ef8932817b014c01d804b014602f408a80c51062255a08ac0530076012c05188311329031602583df014502f6029803b0096028c0d18933136607fc02a808f9712111407e84d50c960db40d7408d847e14f411c808c808308fc01c8a010db635746d5842909b606dc05e8dd51be2085c11f80410e560a8c5a982b105521d3438887670eae096406282d1059e37ac4ab404180821c4415582b3054a1d5c3b3874d04b20b4428f875280a70da40478053007604540128180822b014c583846900760604051804b071e0b1a06ec3d70faa2e041e1842b0a99014e1b48039175e014c50082bd022e28040298039175e1cfc1408b4f1aba36cc01d804b014608fc273811501ba155c6ad83611ad600a208bc03b1496028c025803b0f8a07cc08b814715b105a601c8baf160e36bc6e784231b55045e01d8a8a80a7014c056c5d1011f00ec0b6405386d2014c025823f0472028c273803b0a7a023608b874080a7014c1c2803b0096028c11f84e716aa018c0b9806780722c1c2148b411e5d014e01d8405011a028c01d804b00ce023c75280531d0a1b143278c830301023e033808d0702028c273803b009608fc29e8df304721d04110819e811b012c11f82f7007610146d9803b00ce23f41c680a30702012c2cf8df300a5019e0ae803b80762f6c001897300ce02343148e24811b2f6c569804b011a00ec0518169011e24bc056898682d32f6c033803b1311023e5ed803b131d023601d8bdb000625cc0338dab1c4a0e840b4406780ce2f6c01d804b014608fc2738ad317b206240468bbb130e2644221808e811b06245ed803b094e012c00180a30662263c4978c830ca2023432941898b6a019a0a3c4450b3e03fc365408d964a19b436b8079963e3a242b284d91ca206240ce40318146012c1ce86a10d5e2c94018406797b6077401dc067003a00ec001804b014620c44e4406780ce012c05181ff003a015432286a10076129c001823f09ce01e414d8029073214b4556821d011901e60018ba90739019e02580a303fe007402a86450d4200ec001847f00ce01e40c8806f10ee1e4455284451bea03f41b68e41069d01e6033847f0076053403c844d189a2e9427b8da308622dfc1d0828917fd01e6033847f00760d3402580a3003a000c1ba8bfd155e150c552406788fe012c05181ff003a015432286a10076129c0018067155a37341f8877080cf012c05181ff003a015432286a10c961b5c366800302e205342688d030e123734046838d0aca10d410f834d033a31743b2403b8146012c03c803b00ce2b4c712862901a21914350801d106227bc6ec89f280cf00ec02580790146034432286a10c86193c6418dcd15a607dc4ef403b809601e4051814717b20ddc23a83751c4a11fc569835b01a2190c32781ff003a06845d38495192a019c01d838f0bb6314c1d78435026a085c3b28bf718aa17e40118c771866069613684c88343007441889e680cf12541ad882b13be1e2c2a1806713d1051e051804b01a2190c32784a70a0a320c0d0808c80f3012c11f80a3034a01e456981db028e2b7457280ef149d06966d580390146012c068864b0c7619dc0ff8d5d0786085c12081bb15a611fc71280991cee006a046c1ff011a034432586cd0e12159436b867700060e7c12081bd033b0bac6e84079814600e4025807901a1028e0518148817f0e3c46b40a3817e028a0a5c30f031902fe0a58cb1017e012c4f2838f09fe1944322819c834308744f341178436045a08ac03914021cfc6428d5d169e0a046ed80dd022902fe05f814b870232c40a5419d9986263205fccb1007206745d3804b1aba085c57480bf167a26320cec04b047e3aba0cbcbcd1b9906361c683f2830719b41c3417d83fa171406d8e8282f307144874093871e024a09dc1a10275024e1c588d280b7044c6fc805b06ea024a033c5f30a5a1472025c04b00ce23d20b9c53d0052181c2ba85b308b20cec1f54161940200e41be8d531aba1f5428b8400810b0df464a85890696168c314406780ce012c56982a680cf012c0338a688097388c0258067121e22fc658808511be24540108160802f3134241801682d70ad44884085810a0f1a09dc31b123501ae294806a824732c456d40f786be048a025ce23009502861f7834a8097019c02580f7027602820b0cc4708d213540fc8d368277012c03380f715a6066a092c3290a62067207bc25f021e1014626837d04be0d6c2a7406997f62ee2025c0670096066c56980a0809701a4033825f01ee012c09282911402313466986e909fa081c241813b048e)))) (q (q (ReplayFast.packedGroup 6 0xc40e8807900060e3c048804f000e13540fc809f156614bc795841f142609340108eec813f000c0488ad31551019e0188ed50062001c1b7800301222aa2025c04b00cd02460188ed50121021e10181d1010d0246048803119f205d2043ccf901d6021c116822908da03544168ec8812302440658079094e013c01881d1040613540fc809309da11a41a78c150f121bd4026818f1c12128a049c38f0d9e1b3432686a71ade015c0b1839c812301e4001838f094e013c0188847000e01060e8820301d601043118217045a08a423680d51d9220fc26a81f900421b52027c0311daa013a047c033177e126c186837d189a11741a5404f8006013c54080df00f1013e0cd8003006233e44e48079009e032c1c7837d0006001c04786450d423c5c1ce8aaf0976018a047c0030e922a02043c5311a79013e03c8003006207440278a81154a033c1008c4709aa2844234862681030acc772407980623b540bb407383a22b4c0758125045a08a42ba80d51d9101062988254801b11440204007801a001a017c37d173a0d347728477005d001e0b880031962001a031c43f154d00be6be85c904fe12845df4007801a2aac003807300c600c4017805d001a032c03c846914b607cc26884ed0d9e19e47408a8080f32c1c039c02f001a01cc52d803100ba032c4b981f90fb21fbc0b385fc80e71be4003404186fa04441ee8bf91a9e341c34d85cb076633f46358da6805f0034555800d1c4625cc0188cf9025d00360188655000f000c0208aa50006001c040400b83fe014a003c003000e0e340208031001633e402e80cb00e600340174073806201cc0058cf91a1a00c402e8b4f04f213d4583402f806201741f880cb12b600bc4b54073808200c40058cf9000e0e3402e80cb00f20c045c4807280f300c404d800a80e700c402e80cb12b625ac2cf897a800f000c020800b006201e467c838d00ba0fc4065839d0d42191434f8813000e115c680808700e6297a046c47f185501e6005804100f2084c4b940798f8a0e340188cf900ba0fc44ad897b1b9a1a843538b250cda1b5c03c89791b9a1a9c36b838d043a39440f98dc50956065a03cc4a700f1002e020800b033502060208aac801732c4005402f846e3732006c3011711002e020817100820a64020800b019600c40178e23000601044e4800300820dac4b9400b801a11140208003001629844e982d71579002e00180411556000c00684450082373435086af164a002c1c08383010237cc4e04081888a37343508b250d5e0e0c1c08df305ae295a005c38d00060034020800b136a3864495400b808202041b5800a8103057c0578030801b00340208170801b01040068e230006023455c808113a102360468003139a03bc495408d888a373434f800301220dac4bb400d9c460104046800301260e34222839d0d3e193c047800b871a11141ce869f0c9e1a9c36b86a10cda2c940018809100a25ec4bc84d10156089416084eb073e367c09c8489001600343b981eb06e60f4a046c003011a024e4e8808b125502361c68445073a1a7c327808d011f204c000833c811b00c423f834d06ea38941d581df071a11141ce869f0c9e1a9c36b86a10d5e000c4bd84d106220894160850b0a1a25ac09a84870bce3cac0d284328103024410c4041808200c4019830d005e2c8c42381c917d2318c1458bbf19522c142a5834e8083010401887310101022e0fc8052810300c40198bbf06b20d72033c0330e5d014e0478e00809700cc1ae83c3061a0d3c1f381ad013e0382020c03100660d741e2806f061a3264631845f1732034c3bf834d069e0dd404e830880770afc4c340318076000c4818031071600ec4888031071e00ec2da88ce8063010403380308083000c01d8903009608fc02080810116014c1be80930146139c04682d30051024e0a683d70dc214646ae4053810200ec09d890f0062012c6ae82170082020404580a303fe00ec22180531232015c2528bfc8117010403780ad017a31340b04081814600c41ce86a10cda19146ae82170795010601d804101020e3405f408180620104033c04b014611c403340418082022a029c03b02063bd2020c0030076240c018814b009500c6018803b010100c601d804100a622fc018803b009608fc05184e70126036c046802900461fa415e4093809608fc05184e701b602340148bdb0a79023601d843d122100c601d813b0146012c16b803b0126234c468843700621f1446640538076010445f80530076028c273808d07ae036c21a8bc50f8a31343f380dc811b014c01d808d121e110c062803b18a22462062c03b0389023602987c5070200ec0468115006203141c781050fa21f4c07b88c8822b00ec025811501450316051804b03fa031206dc04b01460b5c033c03b119d014e1c080a300a6019c1eb8127089a101c5c58bc506f62e4c1dc83b30b76133c0f684ef01b613e42308b0681b700ec02580a304ae1f4406d87f480cf1f1401d8067121d045616b88d0811b00ec02580a305ae2332033c03b122e00ec02580a311f6233c3f2817c80a73454025823f190a03cc5a781ed070200ec05184e700a6129c29e8df304721d04033808d038a03163658030811b086c4684067919a088448040538096028c2738bdb0119010601d8041117e280401c8baf00a61e4403340ad8076) (q (ReplayFast.packedGroup 6 0x139c0808109006607e4015803b0436106c037808f00a601ec01e857d0153027c0a880a19b820242047c0330c7a318c01e81bb01fa37aa015c0250056014c03d803d03f2007426a814d176e027c087853104061cd203dc025173a0df40198109020202bc06c812301ea0284383402b89aa00940fc803302120404015803d1c02192c32186cd0152032c03d808f019a043c2e284f108d2050c59440cd82120404022408f83f2380432486b10c961b3426a808f06ee074408082031b6209cc3fc8de708d20d1c093815d0d0e027a03dc4d5007a07440578021029a027c298807b049a023e5db810e80f700cc01e81f91c02190c327821716323b54037402b821204041be808f00de00ac03d85a3069501ee1ee803300ca032c33880af077601ea012c14702c60fa40188e230076017402980250d060334065414782c600c41c0803307d2139c0328e230076086c3e2810f028e171418b874516e61d620b1c101021200c415e803c82c307f4122415d98420dc42df819282b732c407241079a4216fc083405b80ca016a0a2c4d503f21b42066ce231d4a0e041af810d028a08241f1865f17922f4437682c3010610cc6358ced017202640668204829f0174062414d89aa07e42df8bb8829714c419a823f04be074412a831f0aa207220a4c37d1a9e301471a404580fa1fc41398e5508ee063c02281a882370e141ee837b09c204bc08d8bfe828f16b42f1414386ee138c2708c7706a101ae1f480fd0c3d00160c1865080030e6c11284b703f20014000806a827f03d4052404785c2011a05bc5b5016d04ee658807e804f08fc01341398726122a09bc3e51b6d04be1dc845c824f098c1d8409987460262059c289016503b60d38bf303550066076813f03860062092c0410a0a049411f822116a208e429e8740824b0e145a5803a8007000c344412380061baa052c0030149045e0018e96822b000c44c41118006223a087c0031509042e00189828213000c443410580062542080c003111503de001884a81df000c55140eb80062912073c00314cd03960018ac481bf000c53240dd8006217206dc00312fd03560018acc81a7000c56540cf80062602065c00315810316001890a8183000c50d40bf800624fa05ec00313fd02ee0018a04815f000c50c40ad80062b1a055c003145d028e0018a42813f000c564409b80062212049c003111102460018ac2811b000c568408b8006225a043c00315410206001897080f3000c54e406f80062a6a033c00314b1018e001887280a7000c484404f80062572025c0031019010600189d4807b000c55f403b8006298a019c003148100c6001897c8017063c660400780ba28c2001c0670102014c04380030716109a001ccb10006002c5714003801600c4020805d00de001c65880810006018c0198d5f007a0d741868bbf078a126c0298445010e00ec0ad82971ce2013c5cf8ee5018201e45468137026a07c45b882430a36012c578403b801600ec072404b8786173419386330c62109402540878062002c01d8cb11065014e65880310082002c02e8a4c800700c40018d0d00a5020600580310082017403780071962018c0478ada80cf00c400180530d76018e005814880a7002c01d8031008201740378007196224d40338108809f130c040404b9ad62dc2005c03100961aec018804b0082017401d863d009e014c031800b13bd018e018804100ba00ec4d840538062012c020805d00de001c033803b125d013e018804b000e010402e806f00ce18f401d8929135e022c4dd404b809e00c4020805d0196012c0058003154a001c02080030062017403788770f21013e01881dd0136000c01d89c8809305542bb8e94807700c4024804100ba001c037806700c618f4029804f00760e3c213812280f303f418b8bdf1bf9019e5df849b00660d741c08b071b5e02c40a1835f16c238140ca40638076039a029c0410062017401d8100809f010401d86f68093052401dc0650062010402e803b00920144027863d00a6002c23e4053809e00c4020805d0c7a014c0208a6880a70124045803a809f0124001838f008211c452d404980921f14032803b008232c43f1803100820174029804e8093001c0278031177e126c019830d06ba010402e806f0092013c01d838f0082018c4af859f12d9018e018804100ba014e31e8986809f00ec0ee804f088a0b5c025404f809e010401d800314b6000c03182d6809f000c55280030062010402e806f000e21dc2d3404b8006010452d403b871e00c4020805d007611c4518403b8062010402e80cb00961f1431e803b0062010402e82d71299012e018804100ba032c0258a3714620bf431e8a468097001c018804100ba032c5df849b00660c341ae806f12a601261c08b071b5e12140a180bb016101060188ed50006042c03c8031108e33e4003804f00820744101804b00a6043c795847f1c4a023460a83ab04ce000c02483fb1349014e0188007108e01e402780410096014c0488cf9011626ca029c36f010d012e01880410122211c67c80070096357c04789ea809700c4048804119f2053c5698003139d01060188ed5009e00c4025807900060e3c423800703f2010402980ca80830dbc020404b8122013c03c8031108e001c03381d10406027c6af8ee5011e012c529846909aa07e404984ec813f) (ReplayFast.packedGroup 6 0x1d41f1804903b602e478e80f100b608c41198bc904c201642f5845b0a5a18c405a82d5066e0a84020813316fe029a02dc2dd19650166006801507c601240ed80b91e3a03cc2f9801680af0034000815517e1013e3308e88804b07e4012404d862e11a472c404b8382054c1838074808b171407f8044802b00340008d3f002a358c05b402589aa3ada00bc09f02b600c401e85bf0049004e0098016808f027c2df815a808b1f741b8865c808318342b3402583f22ed411d400f801e017200dc14f001e0312008c03f01b1003e67c800c800b014c00680070022003c0008e4d000a040401b4005815e00f4658802502be04fc00286490d62192c31d80070756039465081ff000e0eb4070854b001a00b42468e4d01960f8c0aa80491e5e0e840588217077e15ec01540058036140c0024037825e0df42708e34801f003c08787c5006100ae26a81e71a320adc0c38dff1ce206a2008c00f021e004409580308023014c0068cf9002232c4009c1f100250046006800f021e3794029800707560eec01e824b0195003e029800d19f20044007800d020239343c840279402018a008c02b001a00b40038011190a2d3c04b809d0c710046018800d19f232c40128027002200f47008007075603a4072402b80560b140af8037002204cc0068cf9058a32c43714037801a39340168cf9000e0b140af8c8516a234345a78047000203841d6845517ce12345ae82c3016633ec29d830b059500ae0068cf903da2d3c013c1f503de013a00dc0591c020084060401181f603fc06d4007801a00b40038c850ede2d3c5ea819901c6006a003c0071c4a0242003cd85195600440068e4d19f2017400380a301b6037c088800501aa2c7c367864d00ae03ec09f8045021d005e02781f30215001e1a58377069e00ac00680011c4a32ac00b8e4d19f201740138095006e010400384130a4a0f342f7813718d5001e6558001001a33e402e8017008200b4726801119f62e7c00380e503e600c400586b900ad01060068cf900ba045407b80dd00962c7c5868456806f003467c8e25069e017401681b3036a2dd4020804c804f00b40138e4d1b2600dc738804d095e158c0da804180fa2dda015c6bb0019002e08180a4800f003467c800701ce013c05d806b18890006000800a804f130c2b68b43009900960068cf90075005e0008017001500660ac800c802f00347268295055d00461be834a801b0004020400583da03540ff8b4f01b50006002803d000200445ed8065024900160028001800200c2002c3811696004401d800d0736005c002800d00b6005c01d805d019606140294017801a044c66880e4801b2d44006810f002e00ec0728011011200ca00bc01701ca04346684017801a043c01d805d00223a14362864f1906014a006c00d0066005c03080e4801b004401d8221001a019405780f90031005e7528016803304646444017815e00cc01d80f9001a019411c80110442046410681f30ef5001610d83e31a8e33cc09a82b7000a01b2009c1f901cd00060088cb100020392008c00d0159002e02080ad001e004c00580e5002e00cc47c8010802f04240808017021e04a41ee81410031005e67c88f900622e7405785ab02fe027a005c013001e04240808017040e04240808b9d090632ac3748c4d001603b2009c00f015a004c0198cb101ca388c0084013804a003c01e8cf900a602b400e8cb101ca009c08780131dee01bc1a0839306ce05ec04881031e5602ba013ccf90242014a009c3d10d7a032a007c00f0062345401d801301ca02b401e80270066003c0188381005600be6f9810e80573a1472b8e80804f003c012cbeb0061004e0078b510061003e01d80ad02b607fc009800f004a00ac5698091043a205c33986d3048204e40dd802f00dd00961be803b03fe134402e844d00a60074034400f82b600ec0ff80ad09a200f4012803301fa38045db864b0c8e043c36686770c7619646818469001e00b410e84d90482061c0dd801b01320d3a007c0330076014c10e84d90482003c0c381bb0352099c13986c9015d009601e803b03fe13440af805d00a600740688bb91b1e192c2e185bf0d9a19dc31d8d03043a13642fe8d6102622cf40c582f31705004e0ad84e7007602b406580130066009401e8ad30a7a009c30385e9088218ba015c1ff00a6034432586cd0df2340a012c03b002600cc065815b09ce07fc2c5824b00520eac712853c802702b40ad803b03fe017402980d10c961b3468184690026311c01e4013807602b406581f1003a0e5c1e8869d1b96004c657400d82b600940068073005613540fc84e702020424029803d00762f3c20d864b00de1b3464780a88057003402e802a80e700ac006805d004a0424029803b083601bc04280a0801b00940fc8073001a00ac029803d003a2f3c32586cd00f6032c11d814d0b760b9404f407b83f22f3c325863b0d9a190c04d809309aa08ec5db85bd0b8601ea039c00d047e097c01580250202014c0fc8bcf0c8601cc065844d029101ce3278053020231341be8479026a0f746bb80831801003601580251daa01bc006803d00e6032c628809f028a35040574073807a0e541a084e707a2041c0a5809e801b135408081d1047e097c0398869021e02bc389800d013d01ee3278c5f08f2004c1a28343027a0ae40f4402b804a))) (q (ReplayFast.packedGroup 5 0xc0af8005094e003c029838106be01542ac8b071b5e02c403185d080ab000c0af8005094e003c029835f18d60d32029c28904f60a1c011803f00821dd2026cbdb0121012e00e8004809300ec0248319013d01260af8b4f190a016c002815f0006004400e870c808f00ec0f9815a807f00fc06b4041807e0102016c02d00a5011659e803a80170fa4005401d8006045a00dc0150035006600180be802f000c05e4013800602ba007c1bf0075000e00c806f000601b40004003803201bc658801d002e000c02e8217002600ec59e80908007000c00280328007000c0338017173a00046588013002a0064006806900c6017412e80570a26146c06480290096181c2c786028007003c001401d8062005e0968cb1002e04ac00e4017803200340358016803b043c00e806700a60064006811f07020004022876f0f5e0eac1db8c01079e00ec019815b007a0c5c2e280ff07ea1acc33b8091037e0582022c03b08d2043c08f803302b6014c108803d062e171404881bf1cb100760298019010e012403c80ef037e07f42e2811f07020644026834c803300ec02a810f03de011c0198055021e00645ce801d02b600f4185804480ab04ac00c401d80320e040ab401980622e74000803b008e00cc002801d00a2017c02a864b0c760d9c658815b0212040401e80910b1611fc04f814300ea14b400c8bf500e2085c0308c331cc6346202fccb10025011e023800f00a600540008cb100ea0d9c0484047973a00541a0815b007600f4065804707220be2013c00f00a600745dc401780be0002006c0270019004e00b801280eb005c03f4073802e04ea014c017005101c6310800c80bf017c006406d83b60032035ce4d001901a6214800c80cf0ba40064065996e0032031cdab0019018667d800c80bb3574006405b802e380a02cc6db001900ee00b803a80af08cc006404b802e0852024c01700cd010600b81e2805b00b4006403980e2003201ac141001900ae01c800c802f0034015801719f2000a015c00d1bde000200bc001018e0032003c00d000e0df433d8c11023a012a003c00d002a0f8c0aa8049000e0e0400b81db01723c74078811903820a340154017801a001c00a83e30092055400b807716e200d4015cb7f1b5d005e00683e3000e0e041bd8d0d08c600342148002800f00c4006801507c60124658805702aa2f24130805100ea085c1198017000e1b6c001400780a2004c01f8007000a0e8407580a3015613545db810f1e0203841df80bd18d609d46398b1b0055005e006801502aa01d41f18049179209840ed80b91e3a03cc0208017001a164c0ac8cfa8083003400a805702aa) (q (ReplayFast.packedGroup 3 0x162c00b84d5004d002e00480030026006c08280210016009200dc5bf007603e422380050632030c027816e802716fc01d8009008e004c21c83d10dbe135474486c5006a384c02c80808027005400d80cf003e1272007ccb100110036000810902021e42004c00905da00ca004c15b000a011c0248001002613540258607070200fc014807300460034004800f011a00bc1a884851be6043c5d9811b01a500be1c08df3006e043c5d980d280130e04002803b005e007c18b82450ce619d432b8641008600246d783ab0e450036002808b06ce003201fc15f000a000c02684a7001e014c14a8283052600fc020823c80a7) (ReplayFast.packedGroup 2 0x4003800d0012057c00180050022007422a830b0e1d0026005800900660054007800100e6027a007c033001e00b401a8038801f004c00785d10121004e028805e801f00ac0198091008a085c032400b801e00c2004ccb1001a00f40ad8009007616fc005801903fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21395 : (runProg 6 (evenMask 217) (s21395,get4 s21395 0) p21395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h77 h82 h85 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s21395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z7196,Z1115,Z1115⟩,Z2368,Z3260⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z6590,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u91 Z1381 91),(R (R Z7698 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u98 Z2584 98),Z3570⟩,⟨⟨Z688,Z6837,Z688,Z688⟩,⟨(R u91 Z1584 91),Z7850,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2804,(R (R (R Z4035 u8 8) u56 56) u72 72)⟩,⟨⟨Z826,(R Z7011 u104 104),Z826,Z826⟩,(R u101 (R u98 Z1938 98) 101),(R u57 (R u27 Z3014 27) 57),(R Z5399 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6102,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R (R Z7272 u44 44) u108 108),Z1158,Z1158⟩,Z2406,Z3298⟩,⟨⟨Z504,(R (R Z6640 u44 44) u108 108),Z504,Z504⟩,⟨(R u91 Z1421 91),(R Z7772 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2642,Z3690⟩,⟨⟨Z709,Z6877,Z709,Z709⟩,Z1641,(R Z2856 u103 103),(R (R (R Z4780 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 Z924 82),Z7032,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u121 Z2093 121),(R u57 Z3110 57),(R Z5505 u56 56)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6206 u44 44) u108 108),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z7461 u44 44) u104 104) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2445,Z3353⟩,⟨⟨Z565,Z6725,Z565,Z565⟩,⟨(R u77 Z1489 77),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u77 Z1489 77),(R u77 Z1489 77)⟩,Z2686,Z3786⟩,⟨⟨(R u77 Z752 77),(R (R Z6910 u44 44) u108 108),(R u77 Z752 77),(R u77 Z752 77)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2911 u104 104),(R (R (R Z4822 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1013 u18 18),Z7119,(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2170,Z3173,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z6468 u44 44) u108 108),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7658,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2519 121),Z3470⟩,⟨⟨(R Z617 u108 108),Z6758,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1540,(R (R Z7823 u44 44) u108 108),Z1540,Z1540⟩,(R u101 Z2738 101),Z3839⟩,⟨⟨Z780,Z6976,Z780,Z780⟩,(R (R Z1815 u97 97) u100 100),(R u57 Z2949 57),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1035,(R (R Z7153 u44 44) u108 108),Z1035,Z1035⟩,(R u101 Z2316 101),Z3208,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6067,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,(R (R Z7241 u44 44) u108 108),Z1136,Z1136⟩,Z2378,Z3265⟩,⟨⟨Z478,(R (R (R Z6603 u44 44) u104 104) u108 108),Z478,Z478⟩,⟨(R u91 Z1385 91),(R (R Z7713 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2595,Z3596⟩,⟨⟨(R Z694 u13 13),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z694 u13 13),(R Z694 u13 13)⟩,(R u91 Z1591 91),(R Z2827 u56 56),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7017 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1959 37),(R u121 (R u91 Z3041 91) 121),Z5409⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6138 u104 104),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z7280,Z1181,Z1181⟩,Z2427,Z3305⟩,⟨⟨(R Z510 u66 66),(R (R Z6652 u44 44) u108 108),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1425 91),(R (R Z7778 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u36 Z2650 36),Z3696⟩,⟨⟨Z713,Z6889,Z713,Z713⟩,Z1646,Z2887,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R Z7046 u44 44) u108 108),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R Z2112 u97 97),(R u121 Z3132 121),Z5656⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u100 100),(R Z6318 u104 104),(R (R (R Z189 u66 66) u72 72) u100 100),(R (R (R Z189 u66 66) u72 72) u100 100)⟩,⟨Z1238,(R (R Z7469 u44 44) u108 108),Z1238,Z1238⟩,Z2455,Z3376⟩,⟨⟨Z592,Z6731,Z592,Z592⟩,⟨Z1504,(R (R (R Z7802 u44 44) u104 104) u108 108),Z1504,Z1504⟩,(R Z2697 u100 100),Z3813⟩,⟨⟨Z757,Z6914,Z757,Z757⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R u121 Z2931 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z7138 u44 44) u108 108),Z1021,Z1021⟩,(R Z2219 u108 108),Z3181,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6506 u44 44) u108 108),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1328 u18 18),(R (R Z7667 u44 44) u108 108),(R Z1328 u18 18),(R Z1328 u18 18)⟩,Z2541,Z3510⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z6786 u44 44) u108 108),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1546,(R (R Z7827 u44 44) u108 108),Z1546,Z1546⟩,Z2762,Z3861⟩,⟨⟨(R Z798 u8 8),Z6980,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u36 Z1837 36),(R u57 Z2956 57),(R (R (R Z4899 u8 8) u56 56) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7157 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2329,Z3219,(R (R Z6004 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6076 u44 44) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1140 82),(R (R Z7258 u44 44) u108 108),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2382,Z3271⟩,⟨⟨Z483,(R Z6610 u104 104),Z483,Z483⟩,⟨(R u91 Z1390 91),(R (R Z7717 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2621,Z3619⟩,⟨⟨(R u77 Z701 77),(R (R Z6864 u44 44) u108 108),(R u77 Z701 77),(R u77 Z701 77)⟩,(R u91 Z1598 91),Z2837,(R (R (R Z4747 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 Z910 82),(R (R Z7021 u44 44) u108 108),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u37 Z1969 37),Z3089,Z5461⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6150,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z7427 u44 44) u108 108),Z1193,Z1193⟩,(R Z2433 u103 103),Z3312⟩,⟨⟨(R u91 Z544 91),Z6664,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z7782,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u36 Z2657 36),Z3746⟩,⟨⟨Z717,Z6895,Z717,Z717⟩,Z1650,Z2894,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7075 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2140 u44 44),(R u121 Z3142 121),Z5740⟩⟩,⟨⟨⟨Z247,Z6338,Z247,Z247⟩,⟨(R Z1251 u72 72),(R (R Z7473 u44 44) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2477,Z3384⟩,⟨⟨Z603,Z6742,Z603,Z603⟩,⟨Z1512,(R Z7808 u104 104),Z1512,Z1512⟩,(R u37 Z2703 37),Z3818⟩,⟨⟨(R u77 Z761 77),(R Z6938 u104 104),(R u77 Z761 77),(R u77 Z761 77)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u121 Z2935 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u82 Z1027 82),Z7142,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u37 Z2278 37),Z3194,Z5958⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z6571 u104 104),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u82 Z1347 82),(R (R Z7671 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R (R Z2567 u18 18) u34 34),Z3545⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z6791,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1551,(R (R Z7831 u44 44) u108 108),Z1551,Z1551⟩,(R Z2778 u38 38),Z3875⟩,⟨⟨Z806,(R Z7001 u104 104),Z806,Z806⟩,(R u37 Z1885 37),(R u121 Z2976 121),(R Z4917 u56 56)⟩,⟨⟨(R u21 Z1098 21),Z7163,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R Z2351 u38 38),Z3240,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1150 21),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2395,Z3280⟩,⟨⟨Z495,(R Z6620 u104 104),Z495,Z495⟩,⟨(R u27 Z1395 27),Z7728,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2630,Z3661⟩,⟨⟨(R u77 Z705 77),(R (R Z6868 u44 44) u108 108),(R u77 Z705 77),(R u77 Z705 77)⟩,Z1626,Z2847,(R (R (R Z4764 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 Z916 82),Z7027,(R u82 Z916 82),(R u82 Z916 82)⟩,(R u37 Z1973 37),(R Z3101 u108 108),(R Z5495 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6166,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),Z7438,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2438,Z3316⟩,⟨⟨(R u91 Z554 91),Z6698,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1470 u13 13),Z7788,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2674,Z3756⟩,⟨⟨Z732,Z6902,Z732,Z732⟩,Z1654,Z2903,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7111 u44 44) u108 108),Z985,Z985⟩,(R u98 Z2160 98),(R u121 Z3150 121),(R Z5792 u56 56)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6462 u104 104),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7652 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2486 u104 104) u108 108),Z3415⟩,⟨⟨(R Z613 u108 108),Z6747,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1533,(R (R Z7819 u44 44) u108 108),Z1533,Z1533⟩,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨⟨Z768,Z6943,Z768,Z768⟩,Z1811,(R u121 Z2942 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u82 Z1031 82),(R Z7149 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u101 Z2307 101),Z3203,Z5970⟩⟩,⟨⟨⟨Z406,Z6578,Z406,Z406⟩,⟨(R u27 Z1377 27),Z7678,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u98 Z2579 98),Z3551⟩,⟨⟨Z684,Z6830,Z684,Z684⟩,⟨(R u27 Z1560 27),Z7837,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2800,Z3881⟩,⟨⟨Z815,Z7005,Z815,Z815⟩,(R u101 Z1901 101),(R u121 Z2981 121),(R Z5008 u56 56)⟩,⟨⟨(R u21 Z1105 21),Z7169,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2356,Z3251,Z6030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6058,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1132 82),Z7229,(R u82 Z1132 82),(R u82 Z1132 82)⟩,Z2374,Z3262⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z6598,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u91 Z1382 91),Z7699,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u98 (R u82 Z2586 82) 98),Z3575⟩,⟨⟨Z689,(R (R Z6849 u44 44) u108 108),Z689,Z689⟩,(R u91 Z1585 91),Z2805,Z4131⟩,⟨⟨(R Z827 u72 72),(R Z7013 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1939 101),(R u121 (R u91 Z3029 91) 121),Z5403⟩⟩,⟨⟨⟨Z88,Z6110,Z88,Z88⟩,⟨(R u21 Z1161 21),(R (R Z7274 u44 44) u108 108),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2414,Z3299⟩,⟨⟨(R Z506 u66 66),(R (R Z6642 u44 44) u108 108),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1422 91),(R Z7773 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2644,Z3691⟩,⟨⟨Z710,Z6879,Z710,Z710⟩,Z1642,(R Z2857 u103 103),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u82 Z927 82),Z7034,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u121 Z2100 121),(R u57 Z3112 57),Z5591⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6224,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z7462 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2449,Z3372⟩,⟨⟨Z576,Z6726,Z576,Z576⟩,⟨(R Z1495 u85 85),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2688,Z3789⟩,⟨⟨(R u77 Z753 77),Z6911,(R u77 Z753 77),(R u77 Z753 77)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2916 57),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u82 Z1016 82),(R (R Z7121 u44 44) u108 108),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2207,Z3175,Z5854⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6476,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2525 121),Z3472⟩,⟨⟨(R u77 Z645 77),Z6761,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1541,(R (R Z7824 u44 44) u108 108),Z1541,Z1541⟩,(R u101 Z2740 101),Z3841⟩,⟨⟨Z781,Z6977,Z781,Z781⟩,(R u36 Z1824 36),(R u57 Z2950 57),(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨⟨Z1040,(R (R Z7154 u44 44) u108 108),Z1040,Z1040⟩,(R u101 (R u77 Z2317 77) 101),Z3209,(R Z5998 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6070 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1137,Z7242,Z1137,Z1137⟩,Z2379,Z3267⟩,⟨⟨Z480,(R (R (R Z6604 u44 44) u104 104) u108 108),Z480,Z480⟩,⟨(R u91 Z1387 91),(R (R Z7714 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2600,Z3613⟩,⟨⟨(R u77 Z698 77),(R Z6858 u104 104),(R u77 Z698 77),(R u77 Z698 77)⟩,(R u91 Z1592 91),(R Z2829 u56 56),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7018 u44 44) u108 108),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 Z1960 37),Z3074,(R Z5412 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6142 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,Z7287,Z1182,Z1182⟩,(R Z2429 u103 103),Z3307⟩,⟨⟨Z512,Z6654,Z512,Z512⟩,⟨(R u91 Z1426 91),(R (R Z7779 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2651,Z3708⟩,⟨⟨Z714,Z6892,Z714,Z714⟩,Z1647,Z2889,(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z7049,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,Z2117,(R u121 Z3136 121),Z5691⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R Z6320 u104 104),(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,⟨(R Z1248 u72 72),(R (R Z7470 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2464,Z3378⟩,⟨⟨Z593,Z6733,Z593,Z593⟩,⟨Z1507,(R Z7804 u104 104),Z1507,Z1507⟩,(R Z2698 u100 100),Z3814⟩,⟨⟨Z758,Z6915,Z758,Z758⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R u121 Z2932 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1022,Z7139,Z1022,Z1022⟩,(R Z2220 u108 108),Z3187,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6508 u44 44) u108 108),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1329 u18 18),(R (R Z7668 u44 44) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,Z2552,Z3517⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z6787,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1547,(R (R Z7828 u44 44) u108 108),Z1547,Z1547⟩,(R (R Z2774 u38 38) u56 56),Z3866⟩,⟨⟨(R Z799 u8 8),Z6983,(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R u121 Z2973 121),(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7159,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2332,Z3233,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6078,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1141,Z7259,Z1141,Z1141⟩,Z2385,Z3274⟩,⟨⟨Z485,(R Z6612 u104 104),Z485,Z485⟩,⟨(R u91 Z1391 91),Z7719,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2623,Z3620⟩,⟨⟨(R u77 Z702 77),(R (R Z6865 u44 44) u108 108),(R u77 Z702 77),(R u77 Z702 77)⟩,Z1606,Z2839,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u82 Z911 82),Z7022,(R u82 Z911 82),(R u82 Z911 82)⟩,(R u37 Z1970 37),Z3096,(R Z5477 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6154,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,Z7428,Z1194,Z1194⟩,(R Z2434 u103 103),Z3313⟩,⟨⟨(R u91 Z546 91),Z6670,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z7783,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u36 Z2661 36),Z3747⟩,⟨⟨Z723,Z6897,Z723,Z723⟩,Z1651,Z2896,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7078,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u98 Z2148 98),(R u121 Z3143 121),(R Z5747 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6346,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),Z7475,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2482 u104 104) u108 108),Z3388⟩,⟨⟨Z605,Z6743,Z605,Z605⟩,⟨Z1513,(R Z7809 u104 104),Z1513,Z1513⟩,(R u37 Z2708 37),Z3820⟩,⟨⟨(R u77 Z764 77),(R (R Z6939 u44 44) u108 108),(R u77 Z764 77),(R u77 Z764 77)⟩,Z1765,(R u121 Z2937 121),(R (R (R Z4845 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 Z1028 82),Z7143,(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u37 Z2281 37),Z3197,Z5960⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z6572 u104 104),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u82 Z1350 82),(R (R Z7672 u44 44) u108 108),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u98 Z2570 98),Z3546⟩,⟨⟨Z671,Z6792,Z671,Z671⟩,⟨(R u27 Z1554 27),(R (R Z7832 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2779 u38 38) u56 56),Z3877⟩,⟨⟨Z807,(R (R Z7002 u44 44) u108 108),Z807,Z807⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2978 121),(R Z4933 u56 56)⟩,⟨⟨(R u21 Z1099 21),Z7165,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R Z2353 u38 38),Z3245,Z6020⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z6090,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u21 Z1151 21),(R Z7266 u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2398,Z3283⟩,⟨⟨Z497,(R Z6626 u104 104),Z497,Z497⟩,⟨(R u27 Z1397 27),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2632,Z3663⟩,⟨⟨(R u77 Z706 77),Z6869,(R u77 Z706 77),(R u77 Z706 77)⟩,Z1629,Z2850,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u82 Z918 82),Z7028,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u37 Z1974 37),(R Z3102 u108 108),(R Z5499 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6190,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u85 85),Z7441,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2439,Z3326⟩,⟨⟨(R u91 Z555 91),Z6706,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u77 Z1476 77),Z7789,(R u77 Z1476 77),(R u77 Z1476 77)⟩,Z2677,Z3763⟩,⟨⟨Z733,Z6905,Z733,Z733⟩,Z1656,(R Z2906 u104 104),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z989,Z7112,Z989,Z989⟩,(R u98 Z2161 98),Z3158,(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z6463 u104 104),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7653 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2487 u104 104) u108 108),Z3417⟩,⟨⟨(R Z614 u108 108),Z6749,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1535,(R (R Z7820 u44 44) u108 108),Z1535,Z1535⟩,(R u101 Z2729 101),Z3830⟩,⟨⟨Z770,Z6973,Z770,Z770⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R u121 Z2944 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1032,(R Z7150 u104 104),Z1032,Z1032⟩,(R u101 Z2310 101),Z3204,Z5972⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6580,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1378 91),Z7679,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u82 Z2580 82),Z3563⟩,⟨⟨Z685,(R (R Z6832 u44 44) u108 108),Z685,Z685⟩,⟨(R u27 Z1566 27),Z7840,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2801,Z3882⟩,⟨⟨Z816,Z7006,Z816,Z816⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2982 121),Z5088⟩,⟨⟨Z1109,Z7170,Z1109,Z1109⟩,Z2362,Z3257,Z6034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6065,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1133 82),(R Z7230 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2376,Z3263⟩,⟨⟨Z459,(R (R (R Z6601 u44 44) u104 104) u108 108),Z459,Z459⟩,⟨(R u91 Z1383 91),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u98 (R u82 Z2587 82) 98),Z3577⟩,⟨⟨Z690,Z6850,Z690,Z690⟩,(R u91 Z1586 91),Z2806,(R Z4635 u56 56)⟩,⟨⟨(R Z829 u72 72),(R Z7015 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1940 101),(R u121 (R u91 Z3038 91) 121),(R Z5404 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6124,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),(R (R Z7275 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2415,Z3301⟩,⟨⟨(R Z507 u66 66),(R (R Z6646 u44 44) u108 108),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1423 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2646,Z3692⟩,⟨⟨Z711,Z6882,Z711,Z711⟩,Z1644,(R Z2858 u103 103),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z7044,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u121 Z2102 121),(R u57 Z3117 57),Z5601⟩⟩,⟨⟨⟨Z175,Z6226,Z175,Z175⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7465 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2450,Z3373⟩,⟨⟨Z582,Z6728,Z582,Z582⟩,⟨Z1500,(R (R (R Z7800 u44 44) u104 104) u108 108),Z1500,Z1500⟩,Z2695,Z3810⟩,⟨⟨(R u77 Z754 77),Z6912,(R u77 Z754 77),(R u77 Z754 77)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2929 57),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u82 Z1018 82),Z7124,(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2214,Z3178,(R Z5857 u56 56)⟩⟩,⟨⟨⟨Z300,Z6478,Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7661 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2529 121),Z3475⟩,⟨⟨(R u77 Z647 77),Z6762,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1542,(R (R Z7825 u44 44) u108 108),Z1542,Z1542⟩,(R Z2748 u85 85),Z3854⟩,⟨⟨Z787,Z6978,Z787,Z787⟩,(R u36 Z1825 36),(R u57 Z2951 57),(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7155 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 (R u77 Z2320 77) 101),Z3210,(R (R Z6001 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6072 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1138 82),Z7244,(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2380,Z3268⟩,⟨⟨Z481,(R Z6606 u104 104),Z481,Z481⟩,⟨(R u91 Z1388 91),(R (R Z7715 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2613,Z3615⟩,⟨⟨(R u77 Z699 77),(R Z6859 u104 104),(R u77 Z699 77),(R u77 Z699 77)⟩,(R u91 Z1596 91),(R Z2830 u56 56),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z7019 u44 44) u108 108),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u37 Z1961 37),(R Z3075 u44 44),(R Z5439 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6144 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,Z7290,Z1183,Z1183⟩,(R Z2430 u103 103),Z3308⟩,⟨⟨(R u27 Z522 27),Z6658,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u36 Z2655 36),Z3742⟩,⟨⟨Z715,(R Z6893 u104 104),Z715,Z715⟩,Z1648,Z2890,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z7050,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,Z2124,(R u121 Z3137 121),(R Z5734 u56 56)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z6322 u44 44) u108 108),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1249,(R (R Z7471 u44 44) u108 108),Z1249,Z1249⟩,Z2465,Z3380⟩,⟨⟨Z596,Z6737,Z596,Z596⟩,⟨Z1510,(R Z7805 u104 104),Z1510,Z1510⟩,(R Z2699 u100 100),Z3816⟩,⟨⟨Z759,Z6934,Z759,Z759⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R u121 Z2933 121),(R (R (R Z4834 u8 8) u56 56) u72 72)⟩,⟨⟨Z1025,Z7140,Z1025,Z1025⟩,(R Z2221 u108 108),Z3188,(R Z5871 u56 56)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z6569 u104 104),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1331 u18 18),(R (R Z7669 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R (R Z2564 u18 18) u34 34),Z3519⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6788,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1548,(R (R Z7829 u44 44) u108 108),Z1548,Z1548⟩,(R (R Z2776 u38 38) u56 56),Z3868⟩,⟨⟨(R Z801 u8 8),(R (R Z6985 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1879 37),(R u121 Z2974 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z1095,Z7160,Z1095,Z1095⟩,Z2339,Z3234,Z6014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u85 85),Z7262,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2386,Z3276⟩,⟨⟨Z489,(R Z6614 u104 104),Z489,Z489⟩,⟨(R u91 Z1392 91),Z7720,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2626,Z3642⟩,⟨⟨(R u77 Z703 77),(R (R Z6866 u44 44) u108 108),(R u77 Z703 77),(R u77 Z703 77)⟩,Z1618,Z2841,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u82 Z913 82),Z7023,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u37 Z1971 37),(R Z3099 u108 108),(R Z5484 u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6156,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),Z7429,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2435,Z3314⟩,⟨⟨(R u91 Z548 91),Z6674,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,Z7784,Z1446,Z1446⟩,(R u36 Z2663 36),Z3749⟩,⟨⟨Z724,Z6898,Z724,Z724⟩,Z1652,Z2898,(R (R (R Z4809 u8 8) u56 56) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7109,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2150,(R u121 Z3144 121),(R Z5748 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6458,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u72 72),Z7476,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R Z2483 u104 104) u108 108),Z3390⟩,⟨⟨Z608,Z6745,Z608,Z608⟩,⟨Z1529,(R Z7811 u104 104),Z1529,Z1529⟩,(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨⟨(R u77 Z765 77),Z6940,(R u77 Z765 77),(R u77 Z765 77)⟩,(R u36 Z1773 36),(R u121 Z2940 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u37 Z2284 37),Z3199,Z5962⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z6574 u44 44) u108 108),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u82 Z1351 82),Z7673,(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u82 Z2571 82),Z3547⟩,⟨⟨Z682,(R (R Z6822 u44 44) u108 108),Z682,Z682⟩,⟨(R u27 Z1558 27),Z7833,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2792,Z3879⟩,⟨⟨Z810,Z7003,Z810,Z810⟩,(R u101 Z1891 101),(R u121 Z2979 121),(R Z4948 u56 56)⟩,⟨⟨(R u21 Z1103 21),Z7167,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R Z2354 u38 38),Z3246,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),(R Z7267 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2403,(R Z3289 u56 56)⟩,⟨⟨Z498,(R (R Z6630 u44 44) u108 108),Z498,Z498⟩,⟨(R u27 Z1398 27),(R Z7770 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2639,Z3670⟩,⟨⟨(R u77 Z707 77),Z6870,(R u77 Z707 77),(R u77 Z707 77)⟩,Z1635,(R Z2853 u103 103),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u82 Z920 82),Z7029,(R u82 Z920 82),(R u82 Z920 82)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z3103 u108 108),(R Z5503 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),(R Z7453 u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2443,Z3339⟩,⟨⟨(R u91 Z557 91),Z6716,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1477,Z7794,Z1477,Z1477⟩,Z2680,Z3776⟩,⟨⟨Z744,Z6906,Z744,Z744⟩,Z1657,(R Z2908 u104 104),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z995,Z7114,Z995,Z995⟩,(R u98 Z2163 98),Z3166,(R Z5848 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z6464 u104 104),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7654,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u57 Z2490 57),Z3433⟩,⟨⟨(R Z615 u108 108),Z6752,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1536,(R (R Z7821 u44 44) u108 108),Z1536,Z1536⟩,(R u101 Z2732 101),Z3833⟩,⟨⟨Z775,(R Z6974 u104 104),Z775,Z775⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R u121 Z2945 121),(R (R (R Z4879 u8 8) u56 56) u72 72)⟩,⟨⟨Z1033,(R Z7151 u104 104),Z1033,Z1033⟩,(R u101 (R u77 Z2311 77) 101),Z3205,Z5982⟩⟩,⟨⟨⟨(R u77 (R u65 Z437 65) 77),Z6582,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u91 Z1379 91),Z7682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u98 Z2581 98),Z3564⟩,⟨⟨Z686,Z6833,Z686,Z686⟩,⟨(R u27 Z1571 27),Z7843,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2802,Z3883⟩,⟨⟨Z822,(R (R (R Z7009 u44 44) u104 104) u108 108),Z822,Z822⟩,(R u101 (R u98 Z1936 98) 101),(R u57 (R u27 Z3003 27) 57),(R Z5098 u56 56)⟩,⟨⟨Z1110,Z7191,Z1110,Z1110⟩,Z2366,Z3258,Z6042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6066,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1134 82),(R (R Z7231 u44 44) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2377,Z3264⟩,⟨⟨Z475,(R (R (R Z6602 u44 44) u104 104) u108 108),Z475,Z475⟩,⟨(R u91 Z1384 91),(R (R Z7712 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2594,Z3595⟩,⟨⟨Z691,Z6851,Z691,Z691⟩,(R u91 Z1590 91),Z2821,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z7016 u44 44) u108 108),Z830,Z830⟩,(R u101 Z1941 101),(R u121 (R u91 Z3040 91) 121),Z5405⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6134,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R (R Z7276 u44 44) u108 108),Z1180,Z1180⟩,Z2421,Z3304⟩,⟨⟨(R Z509 u66 66),(R (R Z6650 u44 44) u108 108),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1424 91),(R (R Z7777 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2647,Z3694⟩,⟨⟨Z712,Z6886,Z712,Z712⟩,Z1645,Z2886,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z7045 u104 104),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u121 Z2106 121),(R u57 Z3118 57),Z5636⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z6314,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1234,(R (R Z7468 u44 44) u108 108),Z1234,Z1234⟩,Z2451,Z3375⟩,⟨⟨(R Z588 u44 44),Z6729,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R (R (R Z7801 u44 44) u104 104) u108 108),Z1501,Z1501⟩,(R Z2696 u100 100),Z3811⟩,⟨⟨Z755,Z6913,Z755,Z755⟩,(R u98 Z1755 98),(R u121 Z2930 121),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u82 Z1019 82),(R Z7137 u104 104),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R Z2217 u108 108),Z3180,(R Z5863 u56 56)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6482,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1307,(R Z7664 u104 104),Z1307,Z1307⟩,(R Z2537 u97 97),Z3508⟩,⟨⟨(R u77 Z648 77),Z6782,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1544,(R (R Z7826 u44 44) u108 108),Z1544,Z1544⟩,Z2753,Z3859⟩,⟨⟨Z793,Z6979,Z793,Z793⟩,(R u36 Z1828 36),(R u57 Z2953 57),(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7156 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 (R u77 Z2322 77) 101),Z3211,(R (R Z6002 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6074 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1139 82),Z7245,(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2381,Z3270⟩,⟨⟨Z482,(R Z6608 u104 104),Z482,Z482⟩,⟨(R u91 Z1389 91),(R (R Z7716 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2618,Z3616⟩,⟨⟨(R u77 Z700 77),(R (R Z6863 u44 44) u108 108),(R u77 Z700 77),(R u77 Z700 77)⟩,(R u91 Z1597 91),Z2836,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z7020 u44 44) u108 108),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u37 Z1962 37),(R Z3076 u44 44),(R Z5460 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R Z7426 u104 104),Z1184,Z1184⟩,(R Z2432 u103 103),Z3311⟩,⟨⟨(R u91 Z541 91),Z6660,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1428 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2656,Z3743⟩,⟨⟨Z716,(R (R Z6894 u44 44) u108 108),Z716,Z716⟩,Z1649,Z2892,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z7070,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2136,(R u121 Z3138 121),Z5736⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u100 100),Z6334,(R (R (R Z193 u66 66) u72 72) u100 100),(R (R (R Z193 u66 66) u72 72) u100 100)⟩,⟨(R Z1250 u72 72),(R (R Z7472 u44 44) u108 108),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2471,Z3382⟩,⟨⟨Z602,(R (R Z6741 u44 44) u108 108),Z602,Z602⟩,⟨Z1511,(R Z7807 u104 104),Z1511,Z1511⟩,Z2700,Z3817⟩,⟨⟨Z760,Z6935,Z760,Z760⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R u121 Z2934 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u82 Z1026 82),Z7141,(R u82 Z1026 82),(R u82 Z1026 82)⟩,Z2276,Z3192,Z5954⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6570 u104 104),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u82 Z1344 82),(R (R Z7670 u44 44) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R (R Z2565 u18 18) u34 34),Z3524⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z6790,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1549,(R (R Z7830 u44 44) u108 108),Z1549,Z1549⟩,(R (R Z2777 u38 38) u56 56),Z3874⟩,⟨⟨(R Z803 u8 8),Z6986,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1880 37),(R u121 Z2975 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),Z7161,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R Z2350 u38 38),Z3239,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z7263,Z1148,Z1148⟩,Z2389,Z3277⟩,⟨⟨Z492,(R Z6616 u104 104),Z492,Z492⟩,⟨(R u91 Z1393 91),Z7727,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2627,Z3660⟩,⟨⟨(R u77 Z704 77),(R (R Z6867 u44 44) u108 108),(R u77 Z704 77),(R u77 Z704 77)⟩,Z1620,Z2845,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u82 Z914 82),Z7024,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u37 Z1972 37),Z3100,(R Z5490 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6162,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),(R (R Z7437 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2437,Z3315⟩,⟨⟨(R u91 Z550 91),Z6690,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z7785,Z1447,Z1447⟩,(R u36 Z2667 36),Z3750⟩,⟨⟨Z729,Z6899,Z729,Z729⟩,Z1653,Z2900,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z7110 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u98 Z2152 98),(R u121 Z3149 121),(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6461 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R (R Z7636 u44 44) u108 108),Z1254,Z1254⟩,(R Z2485 u104 104),Z3413⟩,⟨⟨Z612,Z6746,Z612,Z612⟩,⟨Z1531,(R (R Z7818 u44 44) u108 108),Z1531,Z1531⟩,(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨⟨(R u77 Z766 77),Z6942,(R u77 Z766 77),(R u77 Z766 77)⟩,Z1791,(R u121 Z2941 121),(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨⟨(R u82 Z1030 82),(R Z7146 u104 104),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R u101 Z2304 101),Z3200,Z5964⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6576 u44 44) u108 108),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1356,Z7674,Z1356,Z1356⟩,(R u98 (R u82 Z2577 82) 98),Z3550⟩,⟨⟨Z683,Z6825,Z683,Z683⟩,⟨(R u27 Z1559 27),Z7836,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2794,Z3880⟩,⟨⟨Z813,Z7004,Z813,Z813⟩,(R u101 Z1892 101),(R u121 Z2980 121),(R Z4962 u56 56)⟩,⟨⟨(R u21 Z1104 21),Z7168,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2355 u38 38),Z3247,Z6024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6098,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R Z7269 u104 104),Z1155,Z1155⟩,Z2404,Z3295⟩,⟨⟨Z501,(R (R Z6638 u44 44) u108 108),Z501,Z501⟩,⟨(R u27 Z1399 27),(R Z7771 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2641,Z3689⟩,⟨⟨Z708,Z6871,Z708,Z708⟩,Z1640,(R Z2855 u103 103),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u82 Z922 82),Z7031,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u57 Z2067 57),(R u57 Z3106 57),(R Z5504 u56 56)⟩⟩,⟨⟨⟨Z141,Z6200,Z141,Z141⟩,⟨Z1201,(R (R Z7454 u44 44) u108 108),Z1201,Z1201⟩,Z2444,Z3341⟩,⟨⟨(R u91 Z558 91),(R (R Z6724 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u77 Z1483 77),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u77 Z1483 77),(R u77 Z1483 77)⟩,Z2684,Z3780⟩,⟨⟨(R u77 Z751 77),(R Z6909 u104 104),(R u77 Z751 77),(R u77 Z751 77)⟩,Z1658,(R Z2909 u104 104),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1008,Z7115,Z1008,Z1008⟩,(R Z2166 u108 108),Z3172,(R Z5849 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z6466 u44 44) u108 108),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7655,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2516 121),Z3456⟩,⟨⟨(R Z616 u108 108),(R (R Z6757 u44 44) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1539,(R (R Z7822 u44 44) u108 108),Z1539,Z1539⟩,(R u101 Z2734 101),Z3837⟩,⟨⟨Z777,(R (R Z6975 u44 44) u108 108),Z777,Z777⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R u57 Z2947 57),(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨⟨Z1034,(R (R Z7152 u44 44) u108 108),Z1034,Z1034⟩,(R u101 Z2313 101),Z3206,Z5986⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6586,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1380 91),Z7683,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u98 (R u82 Z2583 82) 98),Z3566⟩,⟨⟨Z687,Z6835,Z687,Z687⟩,⟨(R u27 Z1572 27),Z7849,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2803,Z3891⟩,⟨⟨(R Z825 u72 72),(R Z7010 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u101 (R u98 Z1937 98) 101),(R u57 (R u27 Z3012 27) 57),(R Z5294 u56 56)⟩,⟨⟨Z1111,(R Z7194 u104 104),Z1111,Z1111⟩,Z2367,Z3259,Z6054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21395 ok21395)
