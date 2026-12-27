import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s18139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935129162006586) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 120956211920916) (lf 125906229469349) (lf 125906229469349)) (lf 14967038163) (lf 141304358985951)) (node (node (lf 927837191354310790) (lf 9297861658262689251352) (lf 927837191354310790) (lf 927837191354310790)) (lf 61026184060943) (lf 53332690034719) (lf 3326223)) (node (node (lf 84122774184073) (lf 7896017197248293535772) (lf 84122774184073) (lf 84122774184073)) (lf 8120705081) (lf 130857387704486) (lf 3457381)) (node (node (lf 52228882915343) (lf 8486511182484352008250) (lf 52228882915343) (lf 52228882915343)) (lf 96718788228421268019740704) (lf 8121131061) (lf 1135014318951071772))) (node (node (node (lf 1409359877) (lf 963880284506996808) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 90170691190816) (lf 15503515811) (lf 15503515811)) (lf 14295834777) (lf 70926889590849)) (node (node (lf 1204243) (lf 8265105198911463276568) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 9371954918371161129118) (lf 3522851)) (node (node (lf 981871590655615122) (lf 8412670146501176623132) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 1639378441399468076) (lf 3408249)) (node (node (lf 8191210140077751713934) (lf 120955406614536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 598025) (lf 9298276040562678857908) (lf 900827139132686376))) (node (node (node (lf 9597689991) (lf 1008923977362178134) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173604) (lf 130853695766576) (lf 828759099802173604) (lf 828759099802173604)) (lf 6376087579) (lf 141304224686305)) (node (node (lf 83418980840616371454885892) (lf 9371657643955939688476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460909) (lf 123710025212065) (lf 3309885)) (node (node (lf 51129505521685) (lf 9150620974244193681436) (lf 51129505521685) (lf 51129505521685)) (lf 8389140509) (lf 1648386740300103726) (lf 3309953)) (node (node (lf 106113677910173) (lf 84671790792716) (lf 106113677910173) (lf 106113677910173)) (lf 14832738445) (lf 16980599003) (lf 1008913530458210348))) (node (node (node (lf 1155085) (lf 1144039662764933220) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 130856648556636) (lf 7315234853) (lf 7315234853)) (lf 68725718556701) (lf 3547567)) (node (node (lf 5838675991) (lf 8264916049926136627228) (lf 5838675991) (lf 5838675991)) (lf 466983) (lf 64328745918501) (lf 3490133)) (node (node (lf 121506840682637) (lf 9150422816960100646942) (lf 121506840682637) (lf 121506840682637)) (lf 12953575599) (lf 1153054011731837104) (lf 1116999920173121560)) (node (node (lf 1351843) (lf 122055320911886) (lf 1351843) (lf 1351843)) (lf 8043744303020015894674) (lf 141304224719069) (lf 1144021519413788718)))) (node (node (node (node (lf 1204357) (lf 1144021520219095098) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 129752305074196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430150857) (lf 1153061709118554302)) (node (node (lf 10805698697) (lf 6862972505321892069400) (lf 10805698697) (lf 10805698697)) (lf 12819243183) (lf 69825364451359) (lf 3424537)) (node (node (lf 101715094446217) (lf 8412553052910864777244) (lf 101715094446217) (lf 101715094446217)) (lf 12953526453) (lf 8255283307) (lf 3457383)) (node (node (lf 88521357615247) (lf 9298194943326812946490) (lf 88521357615247) (lf 88521357615247)) (lf 1153027620231119024) (lf 7852564533) (lf 878307491057238046))) (node (node (node (lf 2483200005) (lf 131954818703432) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 129753110380576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16711950489) (lf 141304359002361)) (node (node (lf 10403094675) (lf 6420178592157042720796) (lf 10403094675) (lf 10403094675)) (lf 1369129474381430828) (lf 6510338141) (lf 3211569)) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (lf 4362559517) (lf 132507057627309) (lf 3506553)) (node (node (lf 35736342749209) (lf 130851011411976) (lf 35736342749209) (lf 35736342749209)) (lf 1695949) (lf 206716307144760) (lf 1026927928699289640))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 128654538801314) (lf 129754184122416) (lf 128654538801314) (lf 128654538801314)) (lf 14832853203) (lf 141303956250817)) (node (node (lf 117108525703317) (lf 7379454319987958022172) (lf 117108525703317) (lf 117108525703317)) (lf 16174686377) (lf 17248821469) (lf 3547567)) (node (node (lf 1946329101) (lf 9298275991627431346204) (lf 1946329101) (lf 1946329101)) (lf 8388976669) (lf 140203907735759) (lf 878288798956634136)) (node (node (lf 12953329823) (lf 96766418878476) (lf 12953329823) (lf 12953329823)) (lf 16040714383) (lf 16846119099) (lf 1116999921515298860))) (node (node (node (lf 9887652997285959254020) (lf 1144040762276560998) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 11879686285) (lf 12839492374438441811996) (lf 3227913)) (node (node (lf 10671546515) (lf 9297933718055750565916) (lf 10671546515) (lf 10671546515)) (lf 1515687) (lf 134706081079461) (lf 3539287)) (node (node (lf 990879889489084556) (lf 8486313014205142695976) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819325087) (lf 1007715) (lf 878294296783290396)) (node (node (lf 24741763391523) (lf 140747018862606) (lf 24741763391523) (lf 24741763391523)) (lf 1531287650685304852) (lf 1153060609606975724) (lf 954870335466537012)))) (node (node (node (node (lf 1335431) (lf 1008913531800387648) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 96767358402586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16711950551) (lf 2105473)) (node (node (lf 11879424137) (lf 8486313005409049673752) (lf 11879424137) (lf 11879424137)) (lf 16040452263) (lf 12913288357932669026334) (lf 3277083)) (node (node (lf 6789122479188201341064) (lf 9297996768450533867548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526441) (lf 1941739) (lf 3309933)) (node (node (lf 122606218076303) (lf 81372987424776) (lf 122606218076303) (lf 122606218076303)) (lf 1153027619828400288) (lf 16712114389) (lf 1035935127282958366))) (node (node (node (lf 10000375941) (lf 963886881576763476) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 120957285662756) (lf 31338833158153) (lf 31338833158153)) (lf 1117015867253227672) (lf 141304358969569)) (node (node (lf 1220629) (lf 7822131141761518780444) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 6510338081) (lf 3359031)) (node (node (lf 51129505521691) (lf 1080987066340999196) (lf 51129505521691) (lf 51129505521691)) (lf 8389091381) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 53328528777241) (lf 129751499767816) (lf 53328528777241) (lf 53328528777241)) (lf 1695939) (lf 140754200461496) (lf 1135014319756378152))) (node (node (node (lf 10268778631) (lf 131956429316192) (lf 10268778631) (lf 10268778631)) (node (lf 1417261) (lf 1802332) (lf 1417261) (lf 1417261)) (lf 14967070875) (lf 9482770506747171700928)) (node (node (lf 6641530511650192507012) (lf 1080956280014962716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363716797751741415444) (lf 6913040483) (lf 3195211)) (node (node (lf 88521223397525) (lf 6862945487022662680606) (lf 88521223397525) (lf 88521223397525)) (lf 4362592315) (lf 9372026984762365821102) (lf 878300893584719896)) (node (node (lf 15100813469) (lf 129751768203276) (lf 15100813469) (lf 15100813469)) (lf 2752584) (lf 8658067565) (lf 878307492130979886))) (node (node (node (lf 1171471) (lf 1135043458626453624) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 139103053717661) (lf 3244301)) (node (node (lf 14429642887) (lf 7895990175650529263644) (lf 14429642887) (lf 14429642887)) (lf 1368215) (lf 1099008066820260004) (lf 3162463)) (node (node (lf 18144022454295) (lf 8486313017503677579310) (lf 18144022454295) (lf 18144022454295)) (lf 17114325151) (lf 2007267) (lf 878307490923020316)) (node (node (lf 55528357437477) (lf 84672327663636) (lf 55528357437477) (lf 55528357437477)) (lf 121510330785941) (lf 1153060609204256988) (lf 131954483036212)))) (node (node (node (node (lf 1597603) (lf 1116999922857476160) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 130852219371546) (lf 6912532515) (lf 6912532515)) (lf 15101239497) (lf 70927023808609)) (node (node (lf 96766553849992) (lf 9150422813661565763608) (lf 96766553849992) (lf 96766553849992)) (lf 131403384938639) (lf 140202699579551) (lf 3211553)) (node (node (lf 85232590957988797898440714) (lf 7896107269240841109532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16711622825) (lf 1941613) (lf 3391859)) (node (node (lf 8191075032088930599054) (lf 87970057289736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 179226167279622) (lf 16980549813) (lf 1144021518340046878))) (node (node (node (lf 73735) (lf 131955624009812) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 120958090969136) (lf 92919941079177) (lf 92919941079177)) (lf 1794139) (lf 141304358772929)) (node (node (lf 46732801187861) (lf 8486213928416270598172) (lf 46732801187861) (lf 46732801187861)) (lf 16174686383) (lf 8657838113) (lf 3506487)) (node (node (lf 1946378253) (lf 1080989265364287516) (lf 1946378253) (lf 1946378253)) (lf 4362510365) (lf 1957999) (lf 3408255)) (node (node (lf 10625756967207516225564) (lf 8117234002149041668108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1925315) (lf 8389615675) (lf 878304193461829676))) (node (node (node (lf 7379454317793297612932) (lf 1035953271707844708) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702989) (lf 140752387571806) (lf 3288702989) (lf 3288702989)) (lf 68725987057755) (lf 9482761497348356702400)) (node (node (lf 7822230220957683957892) (lf 6420241642551826022428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 134152768102564) (lf 15504007331) (lf 3260753)) (node (node (lf 121506572230805) (lf 9150395795362336374814) (lf 121506572230805) (lf 121506572230805)) (lf 4228243487) (lf 141303419363505) (lf 954870333587488792)) (node (node (lf 15101075617) (lf 84671925010446) (lf 15101075617) (lf 15101075617)) (lf 6107603027) (lf 141304224768237) (lf 1035935128356700206))) (node (node (node (lf 10671480967) (lf 7084252369413516525592) (lf 10671480967) (lf 10671480967)) (lf 130303739076749) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 18143619751945) (lf 9150368772665060474908) (lf 18143619751945) (lf 18143619751945)) (lf 3825639449) (lf 7449927719) (lf 3375457)) (node (node (lf 52229017165847) (lf 8486340042399976734772) (lf 52229017165847) (lf 52229017165847)) (lf 4362477601) (lf 2007157) (lf 1008913529384468508)) (node (node (lf 99517413499043) (lf 6493992585651732906004) (lf 99517413499043) (lf 99517413499043)) (lf 1761367) (lf 14093889002893577404478) (lf 878307492936286266))))) (node (node (node (node (node (lf 155653) (lf 131954483085370) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1212436) (lf 99517413499013) (lf 99517413499013)) (lf 14967038103) (lf 141304358985919)) (node (node (lf 9597722761) (lf 6862900447727854010392) (lf 9597722761) (lf 9597722761)) (lf 61026049777679) (lf 69825498701911) (lf 3195157)) (node (node (lf 10805780631) (lf 8486313007608072929308) (lf 10805780631) (lf 10805780631)) (lf 3825541145) (lf 1925227) (lf 3359079)) (node (node (lf 52228882882575) (lf 8486529196882861523002) (lf 52228882882575) (lf 52228882882575)) (lf 141300197744801) (lf 8389566565) (lf 1144021518205829148))) (node (node (node (lf 2483101701) (lf 1008916280780783688) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 96767761055776) (lf 11745419399) (lf 11745419399)) (lf 16711852185) (lf 70926889394241)) (node (node (lf 1812111379) (lf 8412679151501408124952) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 9371954918370892693662) (lf 3375401)) (node (node (lf 981886983952629915) (lf 1080980469271134236) (lf 981886983952629915) (lf 981886983952629915)) (lf 137451705688218) (lf 139104396091621) (lf 3424633)) (node (node (lf 1318945) (lf 122054918258696) (lf 1318945) (lf 1318945)) (lf 1646728) (lf 2039929) (lf 954870334661230632))) (node (node (node (lf 10134560903) (lf 1026938375871692886) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802173576) (lf 120958090969136) (lf 828759099802173576) (lf 828759099802173576)) (lf 6107586587) (lf 141304224686273)) (node (node (lf 83418980840616371656237060) (lf 6420223628153316507676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16174686381) (lf 17248821471) (lf 3350935)) (node (node (lf 2214830093) (lf 1117024659453181980) (lf 2214830093) (lf 2214830093)) (lf 3557138461) (lf 140203907735787) (lf 123158389325835)) (node (node (lf 123705863954589) (lf 87970325725196) (lf 123705863954589) (lf 123705863954589)) (lf 15906480269) (lf 16980598971) (lf 1026927928967725100))) (node (node (node (lf 1206980094170578948) (lf 131956831969382) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 140752387571806) (lf 59926403915789) (lf 59926403915789)) (lf 12839366271999406669852) (lf 3383707)) (node (node (lf 5838725143) (lf 8412490002516081475612) (lf 5838725143) (lf 5838725143)) (lf 516119) (lf 1603345246266892386) (lf 3359063)) (node (node (lf 121506572181645) (lf 6641611585233067819048) (lf 121506572181645) (lf 121506572181645)) (lf 12953575583) (lf 140753663541424) (lf 1135014318682636312)) (node (node (lf 1368227) (lf 1163278) (lf 1368227) (lf 1368227)) (lf 1744981) (lf 141304224653533) (lf 878304193998700596)))) (node (node (node (node (lf 1335429) (lf 900827140743299136) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 8117288053041151606810) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16711868629) (lf 1153061709118423230)) (node (node (lf 11879440521) (lf 7084360455804573614104) (lf 11879440521) (lf 11879440521)) (lf 11879702671) (lf 69825364418591) (lf 3490073)) (node (node (lf 10268876937) (lf 8486340029205837201436) (lf 10268876937) (lf 10268876937)) (lf 12416622761) (lf 16040960235) (lf 3539303)) (node (node (lf 122606352326811) (lf 6493893499862860808200) (lf 122606352326811) (lf 122606352326811)) (lf 1153027620231119008) (lf 7852433461) (lf 900827138461597726))) (node (node (node (lf 9463472261) (lf 1117002671837872200) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 96768029491236) (lf 1384489) (lf 1384489)) (lf 16711753881) (lf 141304359002353)) (node (node (lf 14161191059) (lf 6641539521041959993372) (lf 14161191059) (lf 14161191059)) (lf 1369129474381430824) (lf 70925010329693) (lf 3309873)) (node (node (lf 18143888236565) (lf 8265105201110486532124) (lf 18143888236565) (lf 18143888236565)) (lf 8389140539) (lf 139104127590573) (lf 3539321)) (node (node (lf 53328528793625) (lf 140746616209416) (lf 53328528793625) (lf 53328528793625)) (lf 1679555) (lf 206716776947768) (lf 1035935127954047016))) (node (node (node (lf 40134926082057) (lf 1144031966183538774) (lf 40134926082057) (lf 40134926082057)) (node (lf 128655344124076) (lf 130853695766576) (lf 128655344124076) (lf 128655344124076)) (lf 16846135515) (lf 141303956119745)) (node (node (lf 99516071190661) (lf 7822176177757792567324) (lf 99516071190661) (lf 99516071190661)) (lf 16174817457) (lf 15101304993) (lf 3162439)) (node (node (lf 51129237020685) (lf 9372062967922403770396) (lf 51129237020685) (lf 51129237020685)) (lf 11658630516849915559964) (lf 140203907735727) (lf 878294296514854936)) (node (node (lf 10805813401) (lf 8707655913298387664908) (lf 10805813401) (lf 10805813401)) (lf 130856783569038) (lf 9372081034554964132026) (lf 1135014320024813612))) (node (node (node (lf 11611119757) (lf 136355549569144) (lf 11611119757) (lf 11611119757)) (lf 15906250925) (lf 139103322218709) (lf 3326217)) (node (node (lf 14429642899) (lf 9371720694350722990108) (lf 14429642899) (lf 14429642899)) (lf 1515671) (lf 134156258156770) (lf 3490139)) (node (node (lf 990878240020267148) (lf 9150395800859894513704) (lf 990878240020267148) (lf 990878240020267148)) (lf 17114325179) (lf 811091) (lf 878297595318222876)) (node (node (lf 55528088969251) (lf 120955809267726) (lf 55528088969251) (lf 55528088969251)) (lf 1531287651155091476) (lf 1153060609606975708) (lf 1008913530995081268)))) (node (node (node (node (lf 1597575) (lf 1026927930309902400) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 120956614574106) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15101255833) (lf 70927023841401)) (node (node (lf 11879587981) (lf 7896044216647034552344) (lf 11879587981) (lf 11879587981)) (lf 12819226767) (lf 140202833862871) (lf 3440927)) (node (node (lf 32437673631771) (lf 9371783744745506291740) (lf 32437673631771) (lf 32437673631771)) (lf 12953526425) (lf 1958123) (lf 3211631)) (node (node (lf 122606218043535) (lf 81372987424776) (lf 122606218043535) (lf 122606218043535)) (lf 1728707) (lf 16712114357) (lf 131954482855966))) (node (node (node (lf 11074117765) (lf 1008922877850550356) (lf 11074117765) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 122056797306916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1117010369560772760) (lf 141304358969537)) (node (node (lf 29139004497941) (lf 7895918118056491204636) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 8657838173) (lf 3408183)) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (lf 8389091373) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 53330676293661) (lf 130851011411976) (lf 53330676293661) (lf 53330676293661)) (lf 1794255) (lf 2056315) (lf 1144021519011135528))) (node (node (node (lf 11342651529) (lf 1117015865977405536) (lf 11342651529) (lf 11342651529)) (node (lf 3288703013) (lf 129757136912476) (lf 3288703013) (lf 3288703013)) (lf 14698569883) (lf 9482770506747171569856)) (node (node (lf 7822122132367603810436) (lf 9150341751067296202780) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973625493) (lf 7181492323) (lf 3178833)) (node (node (lf 88521223397517) (lf 6862999530218191224862) (lf 88521223397517) (lf 88521223397517)) (lf 8523358271) (lf 9372022478413690945710) (lf 878304192119652376)) (node (node (lf 12953329817) (lf 8707854071681992327180) (lf 12953329817) (lf 12953329817)) (lf 2752608) (lf 8658067549) (lf 900827139535339566))) (node (node (node (lf 1215988393071165446) (lf 1144050657881211000) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 97318390243469) (lf 9298167940976811344076) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 8264925057125391384604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954029718) (lf 134156258156708) (lf 3211615)) (node (node (lf 18144022454287) (lf 8412553062806469427246) (lf 18144022454287) (lf 18144022454287)) (lf 1581121) (lf 2007251) (lf 900827138327379996)) (node (node (lf 55528894308389) (lf 8117261028144852451348) (lf 55528894308389) (lf 55528894308389)) (lf 16443482325) (lf 2089087) (lf 1116999922052169780)))) (node (node (node (node (lf 873787397950718084) (lf 1135014321366990912) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 120956614574106) (lf 6912598055) (lf 6912598055)) (lf 16711950549) (lf 70927023808577)) (node (node (lf 96767761825932) (lf 7822284261949826400280) (lf 96767761825932) (lf 96767761825932)) (lf 131404458745999) (lf 9371954918371161194702) (lf 3277089)) (node (node (lf 102815008792731) (lf 9150485866255372320796) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 68726792429613) (lf 3506547)) (node (node (lf 8191210140627843104918) (lf 96766150443016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 179227241021446) (lf 16443547861) (lf 878296496611885096))) (node (node (node (lf 1543626759) (lf 1117009268907638868) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 122057602613296) (lf 97318121808009) (lf 97318121808009)) (lf 6376104027) (lf 141304224751857)) (node (node (lf 83417800140907063963435012) (lf 1080950782456741916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 12987084341976450695200) (lf 3522871)) (node (node (lf 6241361947) (lf 9150611967044938924060) (lf 6241361947) (lf 6241361947)) (lf 8389140533) (lf 69826438324327) (lf 3441023)) (node (node (lf 10625756967207516209176) (lf 5903651734897633214476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1925339) (lf 8523833403) (lf 878307491996762156))) (node (node (node (lf 106507) (lf 131956697751652) (lf 106507) (lf 106507)) (node (lf 7315267629) (lf 1933420) (lf 7315267629) (lf 7315267629)) (lf 68725987057749) (lf 3162371)) (node (node (lf 7822230220957885309060) (lf 6862963500321660567580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 134152768102548) (lf 8634112179769926238370) (lf 3293521)) (node (node (lf 121506572230797) (lf 9297969747952281223198) (lf 121506572230797) (lf 121506572230797)) (lf 8523341871) (lf 141303419347121) (lf 1008913529116033048)) (node (node (lf 8265006124671624773784) (lf 90169483231246) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6107619411) (lf 141304224768221) (lf 131954482987054))) (node (node (node (lf 11745222791) (lf 7895909108658213191704) (lf 11745222791) (lf 11745222791)) (lf 1062946280693858444) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 10330428900450345598996) (lf 9297942725255005323292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639541) (lf 1612349146651181094) (lf 3490145)) (node (node (lf 34636831121423) (lf 7822284277342989189172) (lf 34636831121423) (lf 34636831121423)) (lf 8657575985) (lf 8389599349) (lf 1035935127148740636)) (node (node (lf 125906229436579) (lf 90169885884436) (lf 125906229436579) (lf 125906229436579)) (lf 6376054867) (lf 14093889002893577273406) (lf 900827140340645946))))) (node (node (node (node (node (lf 155655) (lf 1116999922454822970) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 129752305074196) (lf 125906229502117) (lf 125906229502117)) (lf 122060220809366) (lf 141304358887647)) (node (node (lf 10805698701) (lf 6641584554839210524696) (lf 10805698701) (lf 10805698701)) (lf 61027123585039) (lf 53332690001951) (lf 3227925)) (node (node (lf 10268893321) (lf 7822257242551085383708) (lf 10268893321) (lf 10268893321)) (lf 8120639529) (lf 7449976939) (lf 3408231)) (node (node (lf 86441664369572614550798358) (lf 9150611983537613340730) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197695649) (lf 8389566549) (lf 878294296917508126))) (node (node (node (lf 1409392645) (lf 1026930679290298440) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1310752) (lf 15503581351) (lf 15503581351)) (lf 16711950537) (lf 70926620958785)) (node (node (lf 5570207763) (lf 6198817663272125448220) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 9371950412022486253726) (lf 3457321)) (node (node (lf 981886983818403986) (lf 9150539909450900865052) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362559541) (lf 132507057823917) (lf 3449251)) (node (node (lf 18144022470681) (lf 1114120) (lf 18144022470681) (lf 18144022470681)) (lf 876635) (lf 206716776947828) (lf 963877533915988008))) (node (node (node (lf 11208302727) (lf 1035945575126450262) (lf 11208302727) (lf 11208302727)) (node (lf 12550791341) (lf 8707854091473201627184) (lf 12550791341) (lf 12550791341)) (lf 104576584825608357357961242) (lf 141304224555201)) (node (node (lf 99516071190675) (lf 6641584557038233780252) (lf 99516071190675) (lf 99516071190675)) (lf 12953460905) (lf 15101321377) (lf 3440961)) (node (node (lf 51129505521677) (lf 1135039057962696732) (lf 51129505521677) (lf 51129505521677)) (lf 8389042221) (lf 140203907735783) (lf 126456924258315)) (node (node (lf 10805829785) (lf 8117288045344570212364) (lf 10805829785) (lf 10805829785)) (lf 16040845519) (lf 17114816731) (lf 1035935128222482476))) (node (node (node (lf 1206988890263601156) (lf 1117019164512288870) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7315234829) (lf 8781713150650979549278) (lf 7315234829) (lf 7315234829)) (lf 12839492374438441861148) (lf 3178761)) (node (node (lf 10671562903) (lf 1080958479038251036) (lf 10671562903) (lf 10671562903)) (lf 1396149973103722518) (lf 1603345245797105700) (lf 3424599)) (node (node (lf 720662262378037388) (lf 6862972514117985091624) (lf 720662262378037388) (lf 720662262378037388)) (lf 17114341567) (lf 140753663525040) (lf 1144021517937393688)) (node (node (lf 1859747) (lf 129751902421006) (lf 1859747) (lf 1859747)) (lf 1531287651155091538) (lf 139104664527069) (lf 878307492533633076)))) (node (node (node (node (lf 1597573) (lf 954870336271843392) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 87971265249306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14430150809) (lf 1153061708313116862)) (node (node (lf 11879587983) (lf 7896017195049270280216) (lf 11879587983) (lf 11879587983)) (lf 16040468655) (lf 12913288357932669026390) (lf 3162395)) (node (node (lf 10805780617) (lf 1080966175619760156) (lf 10805780617) (lf 10805780617)) (lf 12416622745) (lf 15906726115) (lf 3178861)) (node (node (lf 122606352326807) (lf 78074452492296) (lf 122606352326807) (lf 122606352326807)) (lf 1153027620231053472) (lf 16980582645) (lf 963877533244899358))) (node (node (node (lf 10000343173) (lf 1135017070347386952) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 8707655926492527198244) (lf 31339370061861) (lf 31339370061861)) (lf 1117015867253227720) (lf 141304359002337)) (node (node (lf 10403111059) (lf 6862900449926877265948) (lf 10403111059) (lf 10403111059)) (lf 1369129474381414440) (lf 53332690051105) (lf 3391797)) (node (node (lf 18143888236557) (lf 9371909845535072895004) (lf 18143888236557) (lf 18143888236557)) (lf 3959857197) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 53330676293663) (lf 122054918258696) (lf 53330676293663) (lf 53330676293663)) (lf 1794253) (lf 17249018101) (lf 131954482937896))) (node (node (node (lf 9740205143286557491204) (lf 1026943873429831776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128655344107682) (lf 140749300564016) (lf 128655344107682) (lf 128655344107682)) (lf 14832853147) (lf 141303419248833)) (node (node (lf 117110136316053) (lf 8264898035527627112476) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 141302345474209) (lf 3227975)) (node (node (lf 6241361941) (lf 9372080982320913285148) (lf 6241361941) (lf 6241361941)) (lf 11658900736126092673052) (lf 9372026984762366017742) (lf 878296495538143256)) (node (node (lf 106113677893785) (lf 122055186694156) (lf 106113677893785) (lf 106113677893785)) (lf 22549364808) (lf 2072701) (lf 1144021519279570988))) (node (node (node (lf 13758734477) (lf 138554572824700) (lf 13758734477) (lf 13758734477)) (lf 11611185293) (lf 123709890928797) (lf 3178765)) (node (node (lf 10671546503) (lf 6862972507520915324956) (lf 10671546503) (lf 10671546503)) (lf 1564839) (lf 129757741858980) (lf 3195229)) (node (node (lf 990879889489035404) (lf 8486340035802906968104) (lf 990879889489035404) (lf 990879889489035404)) (lf 12819226783) (lf 1666398940121808978) (lf 878300893853155356)) (node (node (lf 55528894275619) (lf 9445732842930482954254) (lf 55528894275619) (lf 55528894275619)) (lf 14832804051) (lf 1153060609606910172) (lf 1026927929504596020)))) (node (node (node (node (lf 1335443) (lf 1035935129564659776) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 1261594) (lf 3154452519) (lf 3154452519)) (lf 16711868617) (lf 70927023841377)) (node (node (lf 11879587977) (lf 8412553050711841521688) (lf 11879587977) (lf 11879587977)) (lf 16040583343) (lf 140202833862815) (lf 3490079)) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16711688377) (lf 1925347) (lf 3285391)) (node (node (lf 122608365592719) (lf 84671522357256) (lf 122608365592719) (lf 122608365592719)) (lf 1859779) (lf 16980549861) (lf 1116999920575774750))) (node (node (node (lf 11074183301) (lf 1026937276360065108) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 1343524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1117015867253129368) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 8264852999531353325596) (lf 46731190542357) (lf 46731190542357)) (lf 11879702697) (lf 6510321697) (lf 3424567)) (node (node (lf 1946378261) (lf 9298167905236374257692) (lf 1946378261) (lf 1946378261)) (lf 8389091357) (lf 9298226494919463764140) (lf 3359103)) (node (node (lf 53330676293657) (lf 5682263784414951669772) (lf 53330676293657) (lf 53330676293657)) (lf 1925327) (lf 8523849851) (lf 878297596391964716))) (node (node (node (lf 13490135177) (lf 1135030264486920288) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 1818718) (lf 26941055082509) (lf 26941055082509)) (lf 1810525) (lf 9482770506746634698944)) (node (node (lf 7822230220957885309074) (lf 9297915703657241051164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 134702322458773) (lf 6913024035) (lf 3211601)) (node (node (lf 121506840682651) (lf 8412526032412612132894) (lf 121506840682651) (lf 121506840682651)) (lf 4228341791) (lf 141303419363565) (lf 878307490654584856)) (node (node (lf 15100813465) (lf 81373390077966) (lf 15100813465) (lf 15100813465)) (lf 22549364808) (lf 8389501021) (lf 954870335063883822))) (node (node (node (lf 1215997189164187654) (lf 1144052856904466556) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 130304007577765) (lf 8265136760400524181660) (lf 3326221)) (node (node (lf 1253401) (lf 8412499009715336232988) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 1892455) (lf 3318163)) (node (node (lf 52229017165851) (lf 9150422825756193669166) (lf 52229017165851) (lf 52229017165851)) (lf 4362592305) (lf 2056403) (lf 954870333855924252)) (node (node (lf 55528894341157) (lf 84672327663636) (lf 55528894341157) (lf 55528894341157)) (lf 14832803989) (lf 70927023726687) (lf 1135014320561684532)))) (node (node (node (node (lf 1089541) (lf 1144021520621748288) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 129752707727386) (lf 11745435815) (lf 11745435815)) (lf 15101239449) (lf 70927023611969)) (node (node (lf 96767761825928) (lf 7896161310237346398232) (lf 96767761825928) (lf 96767761825928)) (lf 8781505959783715618958) (lf 8265145767599913156766) (lf 3326241)) (node (node (lf 102815008776339) (lf 9371846795140289593372) (lf 102815008776339) (lf 102815008776339)) (lf 1414197357364863002) (lf 1639370194860933164) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 8191147077034557440008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 179227241136134) (lf 16443547829) (lf 878300894658461736))) (node (node (node (lf 122887) (lf 1135023667417153620) (lf 122887) (lf 122887)) (node (lf 101716168319113) (lf 1441840) (lf 101716168319113) (lf 101716168319113)) (lf 6241869907) (lf 141304224751841)) (node (node (lf 83418980732527781374738436) (lf 9150296715071022415900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686313) (lf 15101321437) (lf 3359035)) (node (node (lf 18143888187405) (lf 9298185919634883772444) (lf 18143888187405) (lf 18143888187405)) (lf 4362444829) (lf 61030076833839) (lf 3473791)) (node (node (lf 88521357631641) (lf 84671790792716) (lf 88521357631641) (lf 88521357631641)) (lf 1053962173398220994) (lf 17114833147) (lf 900827139401121836))) (node (node (node (lf 122891) (lf 1117018065000661092) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 1949806) (lf 59926672416781) (lf 59926672416781)) (lf 53332555767837) (lf 3195139)) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (lf 134152566636692) (lf 1876069) (lf 3342673)) (node (node (lf 88521223348365) (lf 8412553054010376405022) (lf 88521223348365) (lf 88521223348365)) (lf 8523341855) (lf 140753663541484) (lf 1035935126880305176)) (node (node (lf 1306097770557636643) (lf 96766553096206) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 14430134419) (lf 139105067180253) (lf 1116999921649516590))) (node (node (node (lf 11745353871) (lf 8486204919017992585240) (lf 11745353871) (lf 11745353871)) (lf 1433647) (lf 9298167940976408625308) (lf 3260687)) (node (node (lf 10330428896601853558792) (lf 9371729701549977747484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362543145) (lf 15973802210) (lf 3514795)) (node (node (lf 52229017165839) (lf 8265006135112823734324) (lf 52229017165839) (lf 52229017165839)) (lf 8657575969) (lf 8121131109) (lf 131954482839580)) (node (node (lf 99517413531813) (lf 96766955749396) (lf 99517413531813) (lf 99517413531813)) (lf 6376054807) (lf 14093889002892771967038) (lf 954870335869190202))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 1135014320964337722) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125906229436549) (lf 120956211920916) (lf 125906229436549) (lf 125906229436549)) (lf 15101255893) (lf 141304358756543)) (node (node (lf 11879440525) (lf 6862945483724127797272) (lf 11879440525) (lf 11879440525)) (lf 11879702695) (lf 69825498701855) (lf 3408153)) (node (node (lf 10805780629) (lf 8264979100320919928860) (lf 10805780629) (lf 10805780629)) (lf 8120639513) (lf 7315742819) (lf 3424615)) (node (node (lf 88521357615255) (lf 9150620990736868098106) (lf 88521357615255) (lf 88521357615255)) (lf 869299194036617376) (lf 7852564565) (lf 878297595452440606))) (node (node (node (lf 2483134469) (lf 1035937878545055816) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 120957017227296) (lf 15503515783) (lf 15503515783)) (lf 15101141145) (lf 14167680481138641207360)) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (lf 1369121227842879528) (lf 1843297) (lf 3178801)) (node (node (lf 981886983952621714) (lf 9298113862040845713436) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362559533) (lf 139104396091565) (lf 3473785)) (node (node (lf 53328528793629) (lf 129751499767816) (lf 53328528793629) (lf 53328528793629)) (lf 181426532859914) (lf 1693423836756607032) (lf 1008913530189774888))) (node (node (node (lf 11208351879) (lf 131955758227542) (lf 11208351879) (lf 11208351879)) (node (lf 102266259734690) (lf 122057602613296) (lf 102266259734690) (lf 102266259734690)) (lf 14967087323) (lf 141303956250849)) (node (node (lf 99516339658901) (lf 6862945485923151052828) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 141302345490593) (lf 3522881)) (node (node (lf 6241394717) (lf 1144046257217454108) (lf 6241394717) (lf 6241394717)) (lf 8389042205) (lf 132507192058031) (lf 878287699444989976)) (node (node (lf 106113677910169) (lf 87970325725196) (lf 106113677910169) (lf 106113677910169)) (lf 14966972559) (lf 17114816699) (lf 131954482970668))) (node (node (node (lf 1206988891270258698) (lf 1135033563021803622) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686309) (lf 130857722298476) (lf 11879686309) (lf 11879686309)) (lf 12839492372788973043740) (lf 3211529)) (node (node (lf 14429659287) (lf 9150359765465805717532) (lf 14429659287) (lf 14429659287)) (lf 1564857) (lf 130307497681061) (lf 3473751)) (node (node (lf 990879889489084564) (lf 6862999535715749363752) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819325103) (lf 958547) (lf 878288799225069596)) (node (node (lf 1351717) (lf 130851414065166) (lf 1351717) (lf 1351717)) (lf 1531274456545771540) (lf 9445872513900345131228) (lf 900827139937992756)))) (node (node (node (node (lf 1204359) (lf 963877535526600768) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 90170288537626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15101255881) (lf 1148555359906676926)) (node (node (lf 10805682313) (lf 8412526029114077249560) (lf 10805682313) (lf 10805682313)) (lf 11745419407) (lf 12913153249393756520478) (lf 3195163)) (node (node (lf 12416393353) (lf 9150422815860589019164) (lf 12416393353) (lf 12416393353)) (lf 16711622837) (lf 16846266603) (lf 3195245)) (node (node (lf 122608365609119) (lf 78074452492296) (lf 122608365609119) (lf 122608365609119)) (lf 9445602264933327044768) (lf 16712114405) (lf 1008913529518686238))) (node (node (node (lf 11074084997) (lf 1144024269602144328) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 8781442902787499622436) (lf 26940786647049) (lf 26940786647049)) (lf 1008923978503880856) (lf 141304358969585)) (node (node (lf 945840594210685075) (lf 7379409283991684235292) (lf 945840594210685075) (lf 945840594210685075)) (lf 11879702701) (lf 8657838175) (lf 3473717)) (node (node (lf 2214830107) (lf 8412724189696705167388) (lf 2214830107) (lf 2214830107)) (lf 3959857181) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 35736342732825) (lf 9445732839631948070920) (lf 35736342732825) (lf 35736342732825)) (lf 1925325) (lf 17249018041) (lf 1116999921246863400))) (node (node (node (lf 9740205152082650513412) (lf 1035951072684589152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128655344124066) (lf 122060555403356) (lf 128655344124066) (lf 128655344124066)) (lf 14967070931) (lf 9482770506747171700960)) (node (node (lf 117110136348821) (lf 8486258964412544385052) (lf 117110136348821) (lf 117110136348821)) (lf 3557072917) (lf 17248821409) (lf 3162443)) (node (node (lf 6241361933) (lf 6641584558137745408030) (lf 6241361933) (lf 6241361933)) (lf 1564735) (lf 8855513644349823500462) (lf 878297595049787416)) (node (node (lf 12953329821) (lf 1146892) (lf 12953329821) (lf 12953329821)) (lf 22549364808) (lf 70926889492573) (lf 878300895061114926))) (node (node (node (lf 918828892453707908) (lf 139654084452478) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 139103322218653) (lf 3195149)) (node (node (lf 14429708439) (lf 7822203199355556839452) (lf 14429708439) (lf 14429708439)) (lf 1564823) (lf 134155788370084) (lf 3277149)) (node (node (lf 1302559) (lf 9150422822457658785832) (lf 1302559) (lf 1302559)) (lf 17114325167) (lf 2056437) (lf 878304192388087836)) (node (node (lf 29140078370853) (lf 140747018862606) (lf 29140078370853) (lf 29140078370853)) (lf 14295916693) (lf 1139548161054703836) (lf 1035935128759353396)))) (node (node (node (node (lf 1597587) (lf 131954483134528) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 129752707727386) (lf 6912548903) (lf 6912548903)) (lf 16711868569) (lf 70927023841345)) (node (node (lf 87970460827784) (lf 8486340027006813945880) (lf 87970460827784) (lf 87970460827784)) (lf 16040452239) (lf 140202699612375) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 7822320292945868685340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12416524441) (lf 2056427) (lf 3482023)) (node (node (lf 7010483411371519295630) (lf 84671522357256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6912925769) (lf 16980549845) (lf 1135014319085289502))) (node (node (node (lf 1006706695) (lf 1035944475614822484) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 140748495257636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1117015867118911640) (lf 141304358904001)) (node (node (lf 46732801155093) (lf 8412426952121298173980) (lf 46732801155093) (lf 46732801155093)) (lf 12953460911) (lf 70925010313249) (lf 3473719)) (node (node (lf 51129237069845) (lf 9371954881531346681884) (lf 51129237069845) (lf 51129237069845)) (lf 4362510381) (lf 9298240007367613317292) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 81373255860236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1794243) (lf 8389615707) (lf 878300894926897196))) (node (node (node (lf 13490266249) (lf 1144037463741677664) (lf 13490266249) (lf 13490266249)) (node (lf 59926672416805) (lf 129757271130206) (lf 59926672416805) (lf 59926672416805)) (lf 53332555817045) (lf 9482770504547611443392)) (node (node (lf 7822230218758660702340) (lf 9371702679952213475356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101167217803412) (lf 15504023779) (lf 3244369)) (node (node (lf 86322065875085) (lf 8486313008707584557086) (lf 86322065875085) (lf 86322065875085)) (lf 8523341883) (lf 132507192107185) (lf 900827138058944536)) (node (node (lf 123708011454617) (lf 81373390077966) (lf 123708011454617) (lf 123708011454617)) (lf 5839167571) (lf 114852675792889672658419804) (lf 1008913530592428078))) (node (node (node (lf 1215997190170861578) (lf 6198808653873847435288) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 130304007577741) (lf 9298167940976811344028) (lf 3162383)) (node (node (lf 13745439023113) (lf 8486285986010308657180) (lf 13745439023113) (lf 13745439023113)) (lf 4362543157) (lf 7449927779) (lf 3342687)) (node (node (lf 18144022421519) (lf 8412553066105004310580) (lf 18144022421519) (lf 18144022421519)) (lf 4362543153) (lf 137455329886418) (lf 963877533110681628)) (node (node (lf 99517145063587) (lf 87970862596116) (lf 99517145063587) (lf 99517145063587)) (lf 1098999269653364884) (lf 14093889002893577404510) (lf 1144021519816441908)))) (node (node (node (node (lf 872488965) (lf 954873085252239432) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 90170691190816) (lf 15503532199) (lf 15503532199)) (lf 16711852233) (lf 70926889590881)) (node (node (lf 96767761809544) (lf 1080980469002698776) (lf 96767761809544) (lf 96767761809544)) (lf 1450033) (lf 9371954918371161194654) (lf 3457315)) (node (node (lf 837756402579759250) (lf 8265096193911231774748) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 1639378441399517228) (lf 3375481)) (node (node (lf 8191210140627843072142) (lf 96766150443016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1646665) (lf 16443416757) (lf 878307491728326696))) (node (node (node (lf 188423) (lf 1144030866671910996) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 129754184122416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6241869851) (lf 141304224751809)) (node (node (lf 83418980840616371656237074) (lf 9297870667660967264284) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 132503030833321) (lf 141302345490653) (lf 3195197)) (node (node (lf 2214830101) (lf 9371972895929856196636) (lf 2214830101) (lf 2214830101)) (lf 8389140525) (lf 69826438291503) (lf 3539327)) (node (node (lf 10805829789) (lf 8117261023746805940236) (lf 10805829789) (lf 10805829789)) (lf 15906611405) (lf 16980599019) (lf 954870334929666092))) (node (node (node (lf 221195) (lf 1135032463510175844) (lf 221195) (lf 221195)) (node (lf 3020201997) (lf 2097280) (lf 3020201997) (lf 3020201997)) (lf 68725987057693) (lf 3514795)) (node (node (lf 2080579607) (lf 7822194192156302082076) (lf 2080579607) (lf 2080579607)) (lf 516153) (lf 59930162520101) (lf 3391829)) (node (node (lf 121506840682645) (lf 8486340030305348829214) (lf 121506840682645) (lf 121506840682645)) (lf 12953575611) (lf 132507124990128) (lf 131954482806808)) (node (node (lf 11208532131) (lf 96766553096206) (lf 11208532131) (lf 11208532131)) (lf 14698569875) (lf 141304224719085) (lf 1135014320159031342))) (node (node (node (lf 13892968591) (lf 9150287705672744402968) (lf 13892968591) (lf 13892968591)) (lf 26941189316623) (lf 1826911) (lf 3293455)) (node (node (lf 10330428900450345598984) (lf 7084360458003596869660) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4362543129) (lf 15503999142) (lf 3391845)) (node (node (lf 52228882915351) (lf 9150620987438333214772) (lf 52228882915351) (lf 52228882915351)) (lf 70922862469153) (lf 8121131093) (lf 1116999920441557020)) (node (node (lf 125905692598437) (lf 96766955749396) (lf 125905692598437) (lf 125905692598437)) (lf 1540282755446358038) (lf 141304358985967) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p18139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c08b4a8386e6076a3a0c3c5151104665a5857104fa0c6c03a8a7b02311cce01b8a8a8e63154c1d984f50e5f0fe41ce472d8a3e0e9423246f188a21bc2392c43f0146046238ecb5f15011c6e00f80628e2f00dc039465b84fa2c220f6c1ed0cb51c0601b80748dff0a045404005800a01ca1e4c4c1088e0f1425040118792004237ec01f150501a601280688deb069454846f1878a2c12364c05f15c9045602f81148233017c08c411780be045a03bc05d00ed01ce02e807280c7016c031406780b6019a0c4c15103111b0e1e28b1a8cbb1b2432e469f8e4a1a7a340c6c30d010e9e39783a6800f1cbc00344458dfa1112370c6fd0dc1077638b81dc8dd71c5c38046d18e661cc2367c7330dfd1b3637a87408d831bd436046b98e3a1b3235ac72d0d69196e396865a8d6f1cb4378456d8e3615b2222c6eb08890e9e36883a68d6b1b3c1d342e58d720b92350c6b705c91a7e35a82e483bb1a7c0ee465d8d420772003c65d000d196e32d8006950301745404ad18c6e2b421f0c39307c1136e1ca84da95c318ec56945ed84de17b2034c05b0266028c570806896db099c2b84b5b84ce0832559c2090b3a2aca225c44b16b52dae01a820c96d3170c1264045808601125b1c05b16c5011602282f295072c2c026830315052d9e1e28447098212725b1c01f16c519ae361866a96c72d8c5b04b6582aa13ca5b1c6d50cde018a5b0c3a107a12d7e13e824896bb144c14682488e33175423246b380722c2a109c2e50ada1c64359420b8426002c1054b5b889215da35dc2e50d921aea347c72f0d1d2c661368b188ddb0c441c3469983761a643764b598cce19be397866e96af0e4c1de4b5594ea093a58ac811103a186440c418983122c525a9c5d50a3d2d4614982f294e72cfc08849bf86d20c8a4ddc9bb028604bc0a389be938b0a5c53949bb938a053c09d89ba938b271409c8a0a969f1e6c3dd82a30f692d361bc82a8969709b45a4c1e104991c1e3928706964312f45904b478a262c1a5a2c03102ae02a406c4011852e144c00846958dfa1a525a1c59915ed2d0659186d496230644588470f8e1e1cbc36a46838e5e1a0a59fc2ef070d1a1638e86848dcb1c943724b3d83c2083a58ec60516392bb62238aec96771b7434ec6c30d392ce61bc81b88023093c0088080954f0c241c346df954e1b7a59bc45102452c162638b04966b170c1274b338c0a1542598c76703921dc238ac0330e292cbe1ca8576965b144c595c26d0ae12ca60f08246964f078410446bf8e5e1afa592c313070d1c56136806e8d371c5434d4b098a26093c584824a96471cbc3764b2187ea11d258fc513049e00641de4b1d8986128258dc4470c0a12fc2504b19852e144c2b84b178b2e17a258ac0a909e52c4e289824e962302a4587c45102412c3600f80649617007c02746918e2a1a42584c1e104f52c1e0f0824e960b18142504a7983c208321c2c5d504ca053c28f8a7900cd0e0e1c1838505e52c0e07a81b500b208ac1564b018b9a147a355c6f50d552bfe0048afd878601ba547c3bf151d2bee02d8025027a018a388c21714d1128e25a83d4893f1bd438843b389460ecc24f4af98a92150c1de46b186d61ac257bc5c30bd12bd618c824295e7031c578c30d05b52bbe02686778cee1cb433241a185d60b9c0d04aed898211e233ac6750d861b72560c365071119a638e86688e6b2b0439a4aeb8e5e1c3a574c435085e18bc2c88ae6871f0d9431b838e832f0bac17381968e6f1cdc39a4ae7863216c2572c4410302045a571c1cf07192b8608b868d0cd92b7e178819695bb1b3438e867a8d7b1cdc35e421f843e13fa56dc9f7136e04b44f84ad9816e280a56bc18114a92a461aa8113060e037c5484ad587da15da569c31915452ac62ca8ab095a30c441b282c707112b3e2bf8a770b521b8e56086e2950708cc1728a830d452a460c282e515221a4a566c14d137d2b2e3908ac98e661b7a563cabb01f92b161848ac38b320b6a560c7370e3d08de18282368d4b1c5c3524abf86120e2255ec0b908ba044c4f947238e4a1c8a55dc65f0e512ae62de85e8846f08dc55bc5a9156b1a9438b872695670c2416d4ab18a4617a20cec6ad0e4106660cc82ef03392abe16185648d8f06dc33786998e5e1a622f5c5990bd5198633086c68d131c943444aad8dce1c2638b87089557116c5284aa98b260c3c2d84aa78e661a1a552c6870d5b1ccc35646b18b8e182a331c6630d620b92381c7370e052a8e2c685b08d1703cc179465f8cbe1a2a550c5c70aed2a7e0858058953b1cdc37145f18b7a18222f6c5110ae3078412441df83be08a2279c44d024113b62f8856f0bd90e46276857109e50e361c882e707192a6e0c58a998152048254bc59b09d52a5618b824295270bb41c44a918e4a1ad2354c02704aa0194153866f0e5e1aa2377c7150ddd2a3e28883bc951b113c2bb4a8b850201d2544c4510779019602d8064950f00e4027407580ba01d2542c313071d1c6639987188d971cb43654a838e6e1ac2540c03d00e918b61b885bd0c5929fe3368a7d8e5a19da346c72d0d1929ee347872f0cf129e638886f50ce51bee37e86fa94ef0f5c1ff462d892a18b43054a7586d6171c1914a7387920202280c2250a0129c620280e7086d29be03581cb02d929b615e8a6b80d609ea534c4d109f5) (ReplayFast.packedGroup 6 0x1bc60c586f08e4b04dc3924b8987822ef25a4c511169107b628a81ec96d71664579420b96d6082a0acc159171131a62ce84ea989300bc6244c67898211d2632c4b307a5307e1d08c1e9727111c5c9472f89ea1cbc24e4675985e19d461d469198ae1a445c74c63818a006a597c393165d2d161e08bbd02c600c4054844d168a034c23d8599061a09b416c4b8f82562e3a588c1571621147628e8b6098c3008c62fc22f030d31766198a8082a311440a84c5b8a2209225e1c3c117853166128824898af12c41e7448f82fa12b421d848e97b710ec35a411f8152047a201c40309390a361468bda98ab121453b4af18b3e03345784c538afa314618285a6989f0c142d54c4186ae3102626c3091897166416c4165818e0592624c23b0419311e39b8bd6988b185c516c5b50bf501de09880768b7716ec2fd45578aae28b2621c3d10cea019a620c5bb090e17ea61fc30f05b530f6187859305b12b0618a8633158129ce18981cd14e5063e303818f09411a062c78ae6891f1a042474c3b828a019a61cc4a70941274612c89d0986f094c5a64c3582b601ba26dc02709b530ce13e8b2c98631a9c1534c2f896a0f4a616c3b90aa5061e01c83a1030e2d8216bc30d05ad2ece18d8b4a96832d042324b5b97660f3201dc03b02ee01ca54dc59315e51bde54d804c8d2f00bc5ad44d789ae13f2340c6f70d0201ca0c3c66b009d01de0b981b90d2e29f403b40ad815a061c0904c2b86160b5a08cc26d02312c761e28b1c985313a42738576984f1c040a54c2589520f4a611c2fb05a130861aa86ba82f705ec38b4b4984de2d2238cc3790559045e21f8131022d1c3e0a384ad08761c6228ec70f0a391bbe3658a7d007a2fa403983f90ddd307e01c839a975f09740324567888e0fae1df8bae87cf0fac2b383e694ef038c53b4c1d88b616141f545f78b6a17da60dc02518352f0e0ad8bc2862f014c18b8110983730340314c1980920e8a60bc72b0b512cf6582804c92f729c421648ff956e08ca44dcb3d04f5222e15b824890f323fc43c80b5016625ea43cc879111602e444d438b86260e2a0cec19d05a12eb65d683d0922b0b041c648ff90f223fc05b8914982b15fc2d34c1388d6165c2f34bd1892a0dc43064a2d84ea2f424e5ca2d1395304620283a308592bbe01b8aef00e90a56148829505e5303e275826f09dd1b6636983d08d231a4436c4c0d8cde302e36a83d0981315545e84c0781d6006a516c25904be28b2225c3f308951be639b86f8972f16045cb4c05942a278c4e78a5500d2280a601c023180300dc0274bff806a03425fec2a90d562e9a53dc8bf11560cc445646c994f61b225fdc04500b12fe628286b497ef09940334bf584ba147a377c16f0939118e23186ef0db20f4a5f9c24d04920d9c14882f297e310ec1d34bef807a0e6a23ec2c304f511de23b83ad08f904b6096825d00cd2fb618f83210c112fae2e189be97d300f41cc4b0b88a2062c24e47018cea0f4a37ec01f006e1c040398b0b009a0d6406f82a1042a1bf25f3c26500c9052e012814b00c52f9601c8398954b0b4455280fc97c72aa410445378afa1692297c52f075e14da280c5470a012f8606f81ab01fd17062df85c107792f7e1ad85f897bb0f040b0847497b7144c5b64bd98b0216a2191c35f06452f5e2da85f88be318ac1b7854b0be12f562bf80fb1576169a4dfc11b137d2f4e1e88bb500e92f462858532979f111c1e283bc979b12a41e64bcb8cde1b545b04bc9975a2d825e3c27300dd2ebe2648bae8e1b1ad4386851e9753111c5d44bc582aa2f0e226847497830eec23a4bbf897e2b925dec03102c601ba5bfc02116fd2eee1f683f30a192ee62288bb782ae2a62582c66b079d2b961e28b0495372b94332415182a22a6a5d8c4b502e62ec41e74bb58d021b725d9c6b50da52ec63698a7d0e2d19ae33586dc975f178c2394bad8d721b5a5d5c67500c52ea61e3849c974f1b6c1e84ba58cea01925d1c43f074d2e8601280648d4f29f4353400f801e01625ccc59d17312e7e2e18322973b1aec3954b9b807a01ca590c44702c62c825ccc20505b12e5e17d85a6971f028c5c7436b8b8e0dac3044b8d804200dc5bf866514fa2e325cac26900dd2e4e25e847296a3043c08282f2859b111c54740bb802a028410782cd01750a6e1fe821285330a6414d82f2851f0a3c5a84b9182b202a409241fb83f6006a5c7c1750882045a548c4c908e51b86370856c8d3710fc0b98a91022d19f634d867c953f00b454f4b8d82e601ca5c5c17d00e52e26054802d07ea042c06943e188020f825c3c03d02e604b45c2c07314fe018a5c1c5050a392d6e0f08b5a8e83142c3a04b81806e01325bfc0f900992df6289874096df0f0c5b74b7b878609e4019806e96df09c403744db84aa01920f6c1e509b506060f680c080d30604034450f87ea0352266c4cd08f11436287850d0aed2d662ad85e30a651ace12a822f16b21aca5b5cb6b05b5036e53e8b6f1501035606d800901a92de6288826b04910a5e14b85ec96af17942ee844b16ae15da5b9c50b04ea2dca5accb5916192dde0c080728c1f0dac2e3860e96eb1c243504b738aae14c2145c28b0bd92dc6365839a96df09f42f64b5f86ce0c8a58dc3e301792c16302849a81db0bcc07480ed00352b9653e807295231a4433e80729513)) (q (ReplayFast.packedGroup 6 0x3a45b6851507dd15c61c38267058a082a229c30d15e6031c2ce86970221088e229830d06be074c1c381e104ce0a1c0e3851704460c8a229c35f1935088e16a8a99076e1724229822318c615dc102822703d9088e1db83bb18c6088c2b848b3916624b4495848b126d24b62438485125922ce45a88b3090623024e8ca3d04b627420e3c30d05b604442ce8c4881d30d7c0f081c7033e03a41c380470116006c01a811083f707ec6224c638196318a659c21d00fa32ca574cae909353336289854e971705f437b4a7f94fe2e2a298c51104de2d240f085310a6613a42738b5f0b862cbc2bb8453077928a60b98a2900e532f60fe8cbc999715f42d345fd8e6a17f2664c21d05392f061d78bc0998f14441254cc583e628d2661c2ed05ce08fa002c0050945319e1fa8c66998300f45ee4b3d80722cf265fc3f3172532f61858c4a984708746114c5783fa30f25eecc57176a2e2a134c26917112a1e5c58bb518e1162e011822f150d13361178a3485f30efc26640d587ea03520e0c1c1033507762608bdc8303162c17c410189aa0772021c043020100a601481808e630f1439840bb801202ea58eca290dfd0646228819116392f762238bdc91ff29f436588fe8d6b017435a40058daa0014369402b80562dba65dc023045e013a65cc6930309300e1178c02967b0e8459e4bf58a0a2fd265bc31b169132d62a5836f0c1132ce1b6829c98470db46114caf85660c445d94c31986201d2363c13d0d8e2bea266c5e309992f9e00f8be697032e0433486d707a1153e1e285530a9e18142b2415d806205745b740058d1e29f4002418b83162d92643c4b5185e321c36a4c6b808231aa26cc22109b213fa655c173173504760f0811c982f037c6108c1687bb02cc5de42f985f202dc16841bb896e06ea075c3dd01d602ba5e3c033178d2f265e48c1e8a1f057c083850e96670f145994ca58a160efc5e74131807a04c2606c3af16952fde1d08b7e8d4f1a9c5a641a5803e0e840d28c0d079e329438d4b1b874232ba514ca7d0da630ba098c0a302612886028801a938f12c452a499982862fda145c59d0aed09960f981ef170502860508b1a847b021c11e808b133208f44e38cab04ca097c514828b1441271e11e89c69957007c6554bff97fe1b4a11ec23d0116269211ec08704791476282851c847b273c0a18b6282eb05d411e4cb18e421692657c03916c219ac5bf4c95861a3252656c4b5184d32ae1d08ba4892305d45c7844109211b8637083e4859b0f1c1664ca9860a08ca653cb3b036d2da625c83d296b30ed41d48b58954b1edc0f987c28de70e541d583b90a662a9429844918d1e1bcc2484ab3825e271a4f9c139029e27ca1f8c3f507d504ce051813280cb1c0403240ab87e202ac0694117847600bc0f08ab30d2d00160b98005022d2d7e5b48b5e98cf111c0af8c6688d3174c2344ca5834e06c437b43ef87de15da556c17d173523fe5f78be917362a0410d8a69155a315238bcc3d01ad069636a86d30dae19bc53e86690e361c5c0d28b80895f0c1447f43cd895e0f32651caa9041d1a5e11d86969943057c65046f7806e1bda34cc10702be0fd434c8ca095ab0fcc56a4af5843a2bd2109c3510425328626583f508ed077610c81dc81ab041c265815f08ee076c62680d4993f029c2024c97820e0fd464b41bb86fe06ea64ec59509e11be62fd86f90975111608583f5086d029605280a30889145e28b824899370c24179472589720f52281c5030e49326625983d4992f057c0694c9595e20b6c2cc847697670d841c4469998960352256c4ad0e1e051c34c45038a062eca644c505074d15b6326838c87df0fbc6444445888a15b2644c0ab07c1321e5918aeb19112c065c48c8704a22c02595c3af1655324e115871984b61c625ffc05f17fd324612d85d5191f141428f4c8d89ba29e6019826d14f1322e2818b2a9913096c2ea872d828e1cb2643c3c102c611ea642cc5319071c243934c2b8e062dc638f85a8821304245b84bff887e2fe255acab5046914ee05881fd185508f629d8490847308f411c82f296e30b4c5ff4b4d84b62d32147c6d300022dc208ec01b014e0a3a080c101014e03ca074c0e9023931f60ba8c7c990314546344c7f8932194a63bc02f047a31da63ec12f167131ee1b783610ca50d2e167834a96a7096c5a94a8982562a22252c4a508261282386c5050e1931e61e081630e2931ce1e0815b0e2930e663984c90bb6178456a8bc2986b0fd45a24ba9878230d2200c44716420f0425e83c700660784136871518722ea42508403080229d40578b4b0772091c03d801a987309b40f0807d1656091c28b89be8e27017c21f8c2f17f21b4a2a0c5050daa1c4c1e985410be630e263bc2d3041131ce1e0815b089713242254b9180be31ca1b4c4eb0b3a08220cdc363070d04761b4811d0335112e23c844b08ed081e2268b90837312dc1be81b883f7081c0fd4c75875a0eec2994ba5974a0f42639c4410d692d7e1268b5f049131c625883d298df1c040314c6d801a00641044c6b878e0202622c59d05b1308e07782f2826704cc08a4aa58b2a13ba34dc2f9154904c6098869a80d311040344bd5860e2f521c2c05b0709063e263818e97b315f42d445bb86a631121abc3570b752ef62c08c22889f0bec5ec43e1889e0f82590c3c11641) (ReplayFast.packedGroup 6 0x288404f417f8b4a0ccc38f89110e6e28b20b8c94b1252244c4a688c111ae1694182845b0b72085438f87290d7a198c37d84bb02e20c720bccaf108ee0ebc191821505ae121c4a589290b4a0c1422d871f0cc605e40bf8a0a85af2bc445888bd08b6169439387210dd62b2460e83e5016215ac16b81e709c90c8e46b8487114907e6186891f120e24d42c381f9048f07f412040cb924a032c46541f9916a24cc46680cb126d078e4a683af126a0ccc4a441d781d2047c00880c70b7e326c1b183ef082e0ecc4598a5482cf23bc45488ed11fa23ec47a88f30b0e121c30a8a2d06661cec47c86e518aa105c47840e9861a03145cc811f0022031c2df8c9b06c60d3c4e083ef022e011c57881d70ada0e34308864b128a059c47788a911fa23e447a858701d2230c628871f0e6e28b4245841311e1059e1868b9912720d3c4a285831286243445d894701962344074c1fd00a6330a065c5b90195031608f8011018e16fc64d836313820fbc08b804701d213740b380c50ada14bc4a288e50a362ca44e540c595e2237c2c38477018a078c22d81f9114e23ac46d84870666091c47341f98a36331c52241e3922225341d78333048e25220b3c047138216fc08f8011018e045c0fc8af111be059c12d82590542078c2b68477018a0c8c22d88d500a62a52199c61914350c8e66389d283c72514199890c82cf03a457880470b7e047c00880c7022e0fbc46f858719360d8c1a788a70646078c0b388e10ada23920b3c8e911d6184c2438166864723943248110848f2ca461e40e9823e004406385bf1382011c186851501d107e647688fb066623620fbc57f0b0a25220b3c8e911d6239c51681658e6a1692063c1cd02c9004600881cd15e6031c2ce89f305ad00460e98011022e2bc41c681670c8615b423b4167802216fc08b838d02ce1324498416780220f0422a85bf19360d8c1f7804715e2129c64a847708ea02c45c4844903a632f448a86110c7e190c0fc8167118e232c0fb88d282cf248c0b38943060a30520b3c72115920f9a008c5bf15e20c340088b6b18962dec27686450c8624c449180110b322dac1868c4b16f617bc2d9857509da190c31f8645193618442df8363069e0fbc023816703f2250c0fbc57f03ed07e623f8405116507de2d2871f0e6e0d5c4a34167915a244c48784870bf61cec3918537189e242410088c68023045c008811183a60e32028c61f0c2a252a008c05102160042065c215060a314438f86bd0e6e198c18e817f1459004618689c1022e011c008823f03ee07f4123401199360e0c02880cb15e2047c0b385bf06c60fbc08b804706e604440fc8a0d00de09c41d984170c9e157c008809c83f30c34578816703f20c8a1d7c935117e121c4a6432381ea12b20fccb7b05b230f42b98c108223109c209864b0ade245c48e891b119222bc4198918818b241c4dc893480a3047c1c181670c2202bc2df89c1008e0b5c606830d0222012416d85930af20b5c01981e7062e01bc0fc8051018a1dac3bf8769042a16941828ab482cf031c0b3411f99360d8c08b804715e2047c1d783bb024607345b58af3018e0e342ce82d715220c8c4f9c31714f1047e4e08047023e031c4f9456d83ae15b250dc5a50e6a0d5a08fc9c1008e326c1b1811f13e72c1c16b44ad944a295452884ad14b516fe64d83631382011c09485bf023e048c16b83bb160d16fe08b85bf03ae0e34264813a8b7f04a464d83631382011c578830d03a6286c08f85bf137611dc5e089f28b7f04a457885bf08ee011c64d83631436047c0e9813a8b7f286c1868c4b18f204a41868c4b16f6166402385ef0b7e2d2a50dc1d319360d8c1f78047061a0b6c2c982d7022200bc2b98af100aa01442168a710252325416b8b37141a02bc111806f03f2006c1d883b7094128361d483ad094127ce5838c4a93830d8464d40c5861a318c00d82d7005e0442057c30d018a02ba4dcc33311c126d6309893683c7078c4a4492d8116278a28acb29188912be1d583b708e90e2e10a84ae85ab085465483050afe2ada08bc2cb008e2bc428a85790b32164c08b82d70162031c16a8455040e11dc0eb892d136a250c491894507ce2b2439085a50c22184c1c58365128d237e46f89050666249a4dac47703ae24aa49ec48b14ed24b61608b8885ab14542ce811705ae031c062804703a60b1416082b7146a0b5409d81250776092a16ac93911ca07c446841178a2a0b5418681d30582045c088492b92562acc4e0492b8272050c50648e3942a04e44e74833860a038c2458ace8a2f174c2e88a528277145c506813b144d15be1d089a48a2b011c186851505b1145e0a3812f1435145615b82c11651114e29184ea87df0d9464d4323818e05b2111c223064626d409d89b8864704d45664223829227ca0f1c8e70666243a057c2db0ae602ba083c907121e186448940e9927a242419988e2808f0d7c07482d7061a011c0838386838f118422f8832808f0d7c18680e905b2326c2b781e3050e0c8c16b8107038e011c1608248808f031c1dc83bb18c6011c0cf8a98838f0d7c07482d7020e0e2c18682d90ade0c8c06384511532130c16b8c4d187a2bc4165864f093210b408583a281d30c341af81d3070e078413380e905e60a1c28b40e9861a0d7c0e9838703c2099c0e382d508a6088c64d8b2f050e))) (q (q (ReplayFast.packedGroup 6 0x2de2135c3ab04d61bcc298c3b10a611af634082088d670ee41d58aa30b62163c29646a38d46219a24bc3d1092e1b4a357c79f0c421eba351c8650c42205234ac8670d0f0e5c424467d8f5a07cc3f8467790da21ac31088168cc7074442a46458fd618743fb460b90de185c436404b80961d8a252c3b707621292304c5b90f1e06d43c445ef96ea13ea2efc77b072e1dda2e2c21f0f3d16fe3fc8771066a0cbc65e87e4865b1f9419887f8864f0c9c3dd832d0fc90c9e19383250f6d16e60d581a9102111de1dc847684673214388417982f21a8c119456d857e2d722a8c81b0fea152619288068a87165427543358ee21fe419a881a8a5303841838ac70b4d125e53e871c88ef006412644698b361efa22cc4b308d105f601e817d00e619f459c445193c6023451e43e989de09d427543dd94fe2bea1c7c5bd0b1a18a42f442e785ce0ba403e856d053a11fc29c85f6858f0c44163838e87af0d8415b834f83a62c92191c5c30bdd0bd62c784ea85670c1c563857f0b5103f61eb80fd0dbe0fa2078c2b301e10b9631f832285a302e450341c3838601f404d41cd839a2c9215dc31105760e1a0cdc44708f102d605c80b50ea1044e56d8149138604ac4de40fb802a2c4a074c721089d037e0e98a8480db0b2c1b2863701be2b8c48a81c90336158c2e2854b0a9201b458f40df85960d9431b8abf15a22b8c48a81d30392066c1c482f503b2068c56080fb05960d9431b8abf15a22b8c48a81d30392066c65a860900da182c1c482f5158203a406f85250ac9037e29c811301be254c4b0895d115a220c38881f30e0a1ab41ee40df842e14e41688985113225d438880df069d0b4629c82d112ee1c442be8c2a85a314e416882e4869f0d645ba42e5842e14e444a88890ea61c441ac8af90e16125c35d80e311250b4610b844f0e3e1c0c0bc871112e5044e4a8888712de259c4b28581043605e45b840e985960d9431b8abf15a22b8c48a81d30392066c65a860900da151429c860b08fe0e2417a81d915820b441a782e50a4a044c5978af903da03a2089c60b033632d4304806d0a4e2bb40d1853905a2150c59b824f0016149429382170a7211fc00a801901a22be424b845108b2044a172c2cb05c9044e089888e85cb18dc2b2411386aa037c35d82e50e161ba434a84fb030a15ac08983ff120111661aa845901be1aec172872b0d2a06140898331089e252222cc35508b2038c1728695030a044c198888088b32284451887b0b362af444e4451842e1c443858c2101be038c228888c80db01b42948b0888a31c44381871f065e113c43f434f869e114419788d288a30d5419788771186037c10d8458869f2314442896b12c6086c37a42d185a22294197894e85a30b441a7832f116e2ac453d434f92aa22ac558833512b50b4638887030e3e0b445ec895885a30cbc22788bc81f718242a2860b08fe32d407d82d112ae0cbc45c42d185a2233c197896885a30b441a7832f12810d3e1a7832f10f90d3e1aa80df065e11dc47b42d192e225fc4818891042a1bd207dc55112f2225c4c3890b12da260406f858101660d3c07d861f0d0e262435685bd15620b440f989828337171c3588a750c122c3c228801703362be22a8c79112be171c3588a750c122df40cdc5290ac9065e0cb819a844b1534112855089b3136427f8395003515d638084da8ae71c045d7456d85d60b9c0cf4537877200641af8361049d0f9e1dc83ab0032092415b8361071a0e1c14982e918120a72149c5d90bbe2cba117c2710786144429a803316f617b45a481e114f20a4c5cf821102ae0c2c5614037845e008c01b40318062055c1f3809c8a5f0e8425145158b822c5a256c3c100dd11de10a84598d761cac227444981ce10121f7c073176a128a1f3c27715f90f96254843b16b50eee1358b59151d0ebe1d086b2847f14441e183bc81e30c4410e823e808703c4021438384e2316a1abc45917e904766468b82806f00dc6008677151500d601a811c818b116c0d5861501890d3e05980fb15762e5a199c57f127a1b8c2d34323862a16c2076c36d01d9082e1878593041630f218ec0e101fd0b5e0e8816d80d605b20ccc593187d046e08d807d033103c60788c06848f161c0c084e50dd61aba07ec0e101f9080e0b480d283f30b0432c41f7991e127c5d341e38a4e184c40d41d7807a0a04618417f89320dc4077860b0aea10120bcc35901be198a0b8c61f0b55059e1ca84ee823f0e4c1d5847907ed045e2e58b2e8223311c38f41078afe1692074c5c51519032e39387210dd62b24272856b07c9031e1d583b90a690046186811700220bb40e98386818b16d4243835d0df102be243835d145901463b9801a808f0ec46164011822e011c562801100a20e0c085809e80a3045c088404795e2011c1f78c9b06c616fc08f8011018e0c340628b9901d2075c0288909116e24fc490893b125e121c0fb833280a3075c074811f0022031c2df8c9b06c60fbc0238af1019602bc08381e300a226d449940af95e216fc08f8011018e075c05780cb8afa161c49240af95e2011c08b83ef19360d3c1b185bf023e004406380c501d227041868b9902ce075c0fc80af03a6091c578817902e2032c0bf88bc81972bc410189050196249a101c17f0efe243c4a485b91882116c39c86d10bae146413d81e10406) (ReplayFast.packedGroup 6 0x161c06f806d14be186440e85bd0bd216643f284e38196113a266c06d072a150c06f837f80da297c1b0c81b0ba2296a025c04b01be0d841b7881a80970d8402541bd872e218a025c36f009609ac06f8a5f0cee12ac1bf81bc8957297c438861b10ea037c33b83b9003212aa1b4c06d072a00640068369041912ae2558248896f167427844ab8772006465a85c7049911f6035847c86ff0dfc331449583a206f616180c6809709ac1b78247187a091c3fa804b15ce038600680170b2220f407087630e2e2b62070c3950856105c10f86951059012e3fa806d0926217c2c487b103e628c40258a5f076e0ec42148855082e12ac25b8a33143e06f424e404b87261d8c24a840b0b220fdc42480b101c2107c025869a892b1d8c0068017107a1c5c3824493872a124a123c06d072a0bd40f38019001a2aa4107839515ce087c2c88867048e10ac20b86871059091e42f84d1107a1fd412387628927163c278436f80da13b21aac39509d509ae135806d06aa09ac1b0c06d0a2e297a1aac4ed0f0109ae06f877114be0edc00b826b06c21dfc312861b0ef21e0c31685bd02422cbc53a859906a90d8606f877104d601b452f83610ef218741c7878286c3037c3b8826b0b1a003400b846b0852034c59781990b860d563b68319864a1dba135ca5f076e0eac23c878108f6188420d877e823f0edc2c8811e82ff125435841138446132c08940f3801a005c068841d01b103a61ca854481bf01b406f891501e605fc04780e882ff037c160806d01e62b8c3be8017076e24540e4812111c503ce160856481bf01b406f82cb0ac9037e1dc80191116037a074c3a30ade20a206fc06d0756003457187c700de274204dc7b110be33143fa409990b6146c436406d94be09ac04d806d06c2037c07483b7001a005c1c68bb315c607240ec8315061203440908a03142a04d43be877f0ef2152c30c878280db026c135838d0136188c036822b04d60edc00680130762005c0bf89e3039e07240e981d90242285404c8059073e0f443698a7d0dde2b5c5cd4099934a02645bd84cc81d3188c1358a5d01d203cc4f182810ac61f6a079c0e9013609ac0bf838c81d303a404d862300da09ac0798b49071a1334121c089134903ce13582450ac614c2074c09b06c209ac3b5829c81370c64036862301361eec40b822b14be0ee400c800d04a628d45f1820d049a2064291831b0de9026e35186af04de30f404d831914be206c40c861f102215ec03683050d02204c07986770a320914280836f0a961fe440a860d01d2085c26884930f12138c40783550dd6038c350409b8632297c357881b0d4609bc61e88190c3e2044079827104d60ee400c8013049e29d43588bed092a2714121809a8a030e5428046af86321aba351c3190d461abe29388168d470c643f2806d0456006400686a3041e149440b46a3863201b43408cc510251a0652f83950a4a19dc2c78c0e8c4709ac51e44ff954a07bc0f887ec8097012c4164389871221d430e88548713188c30b885686ff188c312887086f70e24438862510a90c661358a5f06170dec51e42ab954209320f1c8730c2e21c2079c819103a078c40b40e994be206c40c86130c3e20745e88810818f0dec1be8a2280db01b4079826b147a297c1bd87ad0622205a036c26b147a297c03680c70a4e148c155837b0f75031e03680e9018e0c2c34086e28617297c1358a3d01e621dc357830b06f60a663f283450f7503a603680f309fe146452f852505320c6418586a306fe21c442f87f50b02134427186cf01d10dfe079806d05320c6452f837f071220642f5c61f10210e26310862310a50dfe52f806d01e6149414c8319061609ac51e839507260dec2e988190fca29443098347066220743b887f908da1684550429984d628f43df8a5e80db03cc52f831506221ebc14c87b10c261ecc03680f306220a643d883090f3a0d143cd42998a4e148c155879a81e713fc1358a3d14be03cc1bd82990a4e148c155879b0f761f1438e8caf15a229743da853f0f990aae1d883ab072a0ee45ab826b147a00640068253146a08445a485c30bd50a6652f826b147a0dec1c4881681e7297c07986b3071219da079c4ff106621ec38e80f282ff004c1d881c9010103ce419887b04d628f452f80f30a9605fc512837b1036090e52f83b90032005c1278a750d62062c2e98a5082ff297c1bf84b910361d443e8881104361be4405856f072e014c4078755080e1044249817f101a206435887890b0a0c1c60b87f881e720cc43d84ff04d628f452f8013002e011c10e82430556022414c8a2506fe12e440e881b1022184c029807d1032104407942ab84fa28f44f1803d00ea19fc355837b055521ee135856290ef0dec40d483384d628f452f83890f7f0dec3cf438984d614dc1c444ff89ea09ac51e8a5f09fe0dec3a84777904e087c3d04547872a0064006886510ba1f2427e821f0a8e1ebc10687dd03e20a8451545458a8a13f227fc39509fe1dae1748a928ea30e542e288148a631bcc1d585308e7316f4597471d995e2b440234705816e27ea07ec0b701f91c0622d87788df3015c1d146f5872a0e4c37c880710360cdc30d87f50dea21d237cc39507260d1419f86130fca1fe440e86f58b3a2a82357c6af0f611b8e1ca8019001a2f8c36fc58f09dd09ae13580190572)) (q (ReplayFast.packedGroup 6 0x2e4025806f0c2e03ca05cc04b0252011c070817f03aa01bc06f806d14be206c3f28a5b0b9e280405980b90eaa108c406412f8712207440d86151021038603780470096037c0368a5f0b1a04bc59785c301c21fe419787e4825f07cc1b7846b008e10a42c6817f00de012c09480df00da0edc00b85e90b8604940f189f1025e27da0f9c4cb06dd078e094887906521f8c059875282ff01bc023804b0252003400b80d908460342089c0df02fe044c1bf417f808e163439c411382fe044a0eac3b7075611e420d847a82ff0d040254113809601bc079c3390fe901be554804781e6012c0bf81e301e6011c089806f0422166439c411381e6297c31080f3009605fc194880681e7012c094817f01be0cd406f8819008e1ce42cc824680df012c094800d002e07541354047802e012c09483b702fe049406f8a5f03e6206440b881d0c26206c0378113008e03cc111404781be07cc08987e51032297c40e861310360afc0258129001a005c23580d9008d044e52f80df03e6205c0378819103a184c40d81d5022501be025812900da0eac0068aaf00dd07ce52f804b02fe0ac4025817f03c70ca4402417f809604a406f806d14be003400b817f057e07cc0f185c31686304c06c821105eb0ce43f941f394be037c0bf82bf009604a4036800d002e206440e86131036170c5a18c130fca03640f942bf8a2e2c520bfc0df14be0e541c98aa102fe0afc1bd88190bd6206a15fc04b025201b41db83ab0b2e11d4276417f809604a453a83b7002e04940bf812083c7078c310861b10e9044e06f8a5f0b321ce440e86191022005c0258129076e01b45a18125022507560368b430096037c52f84ed0b321ce400b8129076e049400682bf103a1864408846b01a60c34408812907560b6438a81d512550afe2cc87390563186c1948808848f012c094800d002e091c135c0d907ea03ce0258129001a005c06c859701be01b452f85e701e616f428b85231021091e06f806d04221f940f9c4ed008f297c03680df009604a41d58395001a091c40e8619102e2044235880d01720d0c19787bb0ff209142e18ab11026132c4fb8143136e2e5438a856113f6011c0f985c4848f16f409483b70756005c597859708ea18b4090832f14ea1fe2108ca5f072a0e4c30d82110b2e0fdc23585170b7a2b52108c36f009604a452f83b7075611d4108837d06720ca44fb87f70fc61304358421182520edc00b809b0c5a048453a83290fc602e43fe409b907e02e43fb404b85ea091c158806d072a012c275859501360da43f9409b80da297c12380df00960e5427585950cee0ac43108aaf0955012e17a824701360ac4025826b01be01b452f8019001a083c108838b057e13c433b42bf8c4a11bc42882bf06150e2e17a809b00320034108820f048e0ac4025826b14be0ee41d5838f08de11c428b88530b7a0e2c65a82bf018e2f145aa438f85ea091c3f982b106d30cec4384361872a31a217aca5f048e037c036826b00960ac423682f506f619dc04d849506d10bd60368a5f048e09ac02582b108da296c04d820103fa12ac310885d0a361f22123c09b00da0064006824719460aae1ca82f4848f0ac452f83b9072a00641c9822b06c20e3c305824718ae164c155424786c20ac4115838f0136124c123436181360ac40258a5f076e0eac5708aa915ce0d842c882bf08e6132c06343618032003435e82108137026c61e836088db11b452f436181360ac4025826b00da297c1b0846d88de166455c851686c3297c03680df0cee0ac41bd826b077200640e8847d018e0bde15c8248813701b452f809b05ee296c1b085d110e10d8604d836109ba0bdc135804b14be0ac41bd846d0b420e541c986210c361fd4266887485ef026c158804b04d6297c23782f7089f21441c5c62510d50bde52f82b1013609ac025846f08e20d8403682f70c4a1fcc1c581f303ea113c3e482bf04f60584063438b8a2e0eac1be8325143e20145e28a7485ef297c28b85bd165e15e42f887eb10a61f5c17b87a703e60a8c1c542f78be21f5c2de8b2f0af201b41ca821f109e086c1ca821f109e0bdc2d4871f0e0629a419b853909c61f0228bc51710ae186c42945178c4a1874439444f8f4e18943d7438f95a61eb204dc09b04d6012c23782b100da297c070c58d165e0e3c2e18645064a1ffc30e880881370d8426e85170fea026c1588a5f072a0e4c227860b01c21336550854889270cec3f8444f80da00642b2856d0ab90d86158804b04d601b452f8361072a11bc2278c9d109a189442e444f8926213430e838f10c10d86158836110be0cec3f6436180da0e42158c06d06c20e441b0804b08aa09ac06f806d14be0e5440984cd0a2e206c2378471102220342c382b10f3e087c57088151032186440e85f10fa214c410d87e5089e1c7c065870303ea29a43dd853909c70afc2b042b181be204c06f826b0096145c40d8471101a161c237881106c2115429887e503e60ac4271881885630d8406f8517103609ac025846f102214c4266806d077200642c685e90b861fe4193824f056229aa298c0df00da297c2cc8c3d0bd220642de85238c32207228bc06d14b6174452f44f1857e1592266c0df102d0d8606f806d14be0d84266804b08aa09ac06f846f08e2204440680df1026079c00c800d09e220645698ca289e3) (ReplayFast.packedGroup 6 0x34009805907260fdc2cd859704220af42318a01190e27f2231c39307ee165c2cd821114a20f8c0a08463184e1df403589cc88c7050421d8462883717fc1124407808e02c42618407083618441d085311346211c435875f07fa0c1c56385aa8a63101c1ca8013153e087c0dec1bd108d149e15a8af486a30e541c9835306a221bc55088028a4b06c40da87708a47116c40d451b8602169c39a85ba866b1eb419a8862891f00f424745179076116c43844f1837e049a275c57b0a510aee0e7800d058201ac15d889a89c702cc3bf44cd8eea13060258747016e1db2097c00d002e04bc111446f9542093a22ecc6d072211ba0e3c1c7107a1e0422e8854838f071c3808774862b0edc00b8121075611cc41e8781100e21543cb8abd0fe90b461dc83ab05960b042994223801a005c55380d681e701541d140df85d62cfa062c373076e005c04781cf0392048411180df01e62cc406287468277011c324800d002e066406981cf062a0064006801701ae164c1a18c3d06aa02e42b840c58f0603143c0412f839e034a092c4bb003200341078a35025e0edc00b829f10a20ce406c877d02760494122847b0926117416841af8ece06bc0d5874689770e542a14329902a0ca4400436f86de213a25bc5c307110bde1dc801905ed06be3bc875b035e2042255c08f0745125640c82a50f5d0bde16182f6871316345974327864e1fe41c487e289271f943ce82a30f9d0ce6006806b11350c6618c876d06521f8a18cc33906310bd617a8818891719f442d4337876e0ec4300849a86170a6418587f5066e1f2a185c33f0615121e16182c90ab60caa23ec81b0fca0d1c3b842998532206a195c36100320034195447b8f46203415187d4832f01f40cb44538b2a114a237c12f1469108e211865714bd11b60e7838680db0064006805300da083a0fac46d10ae07d43cc446d88da1e3c241878c88db121c2458840871f215c3b2838f0f31113e006801300b215ba1bdc37b0fb50e3e1838be086770e541c9844e865708241c840cd8b3a0e5410284ee80db0334036432584522d4218bc247081a1d22028c82d101600640068013002e06cc0d680510f160cac3fd85c7137d0b9e405882304d620ac3128a5f0032003400980170ca60b9c0d981ad036a01443c5875716d62fac3f383250ff50b9e4178353104620ac312830107021b143918c15103e0e3c237426b90160394417861d06a6297c31d882d05ce0cfc19d873f0f7a1f9c3308c5704d61e8417e838081cb18bc02340c9803200340098017034606cc0d680510f16032407283170f420a9415187bd0fa6091419587fa867b20ac416880b0602208c312881f08b6305439486fb067a06b43c5824708590cf64118393097611fc4bd43239016208c417861d14be11b43298823105e11b441583010c3a0edc1c983b108de0e3c40f8c150e3e2a741918b6b0fce0c943fd8beb09421e2c538893d10410c8e1db83ab00320034009801700a211d419c833d06521f9c3de87fb0b32149c191438f803200340098017071e2bc402883390fcd11be1ca8019001a0e4c0098017086e165c2bb85c30ff60c9419487e7019e0142236c61d14be18ec416833f06760cac3de87e70ff6315c3d082a3048a1f4a173c5bb015e11fc241878b01de2082135c019001a004c00b81b3036a014454d875682e320b441785b5008e1844411826b104e0b9c415864f060a14040b887d30e3e0d6c39b85fb015e11fc077878a85cf19241bf426b808e09ac324882884d720b441785b5008e1844411882b0c9e15ec16585a50e3e1cdc13580af0fa61e2c63d81c905ce0e1a235c22b01360e4c308864d0c8218d4261880b105a20bc180857b0b6a0d4c2d3871f0e6e16ec2fc826b0a721f4c0dc878b091620842098407080a1d5c40f80dd03520cec19f8bd50fce14ec3de42f585ea1dfa229c39508a5113e2cc857687130cdc3dc41d984560064006808b058608340ec8a34819f033c1c44423889e205a201c80f0906207206fc00d002e037c3ba438f8192165c1c4438b8b2e1ce21c4c39308e20fda1bfc395044a13f21bdc86f0a7e218a1b7c47f090603bc42243698fbe1404433435f88fe121c241879701de2122186c20506190d0e1dc83ab0a5a2e642994335842e32a20cec58103390cbe43687f10676205a0f8c1f10f610cb60f98550844b0ee400680130762005c11284d90a990c361ca84b685170e541c9828a86171eec19d87b683e707cc19642e590d6211c3af87f105ca20e2100c2010b3a059a172c0b70a51067617d819d172d03be1c980ef08090afe1ca85790af6160c275885c85630c1c2d3426b8a7e2f7a123c047072603bc20284c318fd084604c87c683eb121442541f386760cac3f141f18f3a0cec3cf41e38ade0e8c3d041d98ade0e8c41281f10f7907561ca86de81730d9405c411b837e046a08bc4c5022d02be30a80ae83730ad4659418d8b1a0b920bfc147037104be27f87a90f3a07d43cd4117876e0ec40c6840282270edc1d5800d002e035c239816a81e707640e7877881c307fc1c840df81a6088a05cc3b9076e0d7c08b40b58a4a0aaa04dc3950eed01be1dc801918b101b61c9859f07ed012e05a87e901661d62023ca5f00da037c0258129008e044c037817f01c207540978a5b017221d42e78a010836026a05cca5f01c2)))) (q (q (q (ReplayFast.packedGroup 6 0x280c07a80470986007c1db83b10942126c0b7840d013629440a084b5194e30ba04dc0470756039c5c9406d8216280c02384c3003e00441db83ab0c0a181c31580e914ba05a415c8a3d00da11cc5288b1d13c6020c65689ce80db004402380e90c022cbc0858a030102007c1ca840d15aa166c2cf8a5100da050451a85df14de13fa040c0470986012400f80111046020402987a101ba1f4c15c8501147a209c10b809b0c6e18bc315880b105a032419e40dd8102014c3d080490022011c13e82150136181c07481688137011c2618011076e0ec424d8417081a20ac40f857f046e0c8c32181708103011c2618823003e068c00883b9076e0e54006801307621d5c02c81b5035608ac10f8ae910161e2c04d82c70622308c41787d30aa614fc52e401f808e0edc006801307622894040818f003e02540478117021a01644e78a3d01ba09f4512801f011202540408011008e0ee41ca800d0026278c086828100b2297410f85550a9d037611582390d5228d200fc56f01ca296c06e8a250102011c26383b7076226944e78b61003e1b4c5d286ef04ba1142072c0dd0102011c51284c707560a4c2b789a5139e20b44118b630252117c0cd8a5081bb289404083b70762011c26380850ade278c37786d88103289402384cf0102289452a83f900220e54006801301ba15bc1cb810d086a0164072821f03ea0dbc43440dd801a005c41184a9090a29443c58c97037e05aa040ca2501ba020452a40dd899e011a040ca2500220edc1c98017020e208c3a18841080a03bc17782f10f1e037429c810314b614141e9810f0daa1b4c1d38bf117221224509808110ad040e29c80470ab628f42b7808913c60a7414087d681bb004402380dd14b6155452e40dd944a041c1c98841080a040c3ad80ef0f1e0bc406e87431046011c308812f07a6294436a86d308760e9c35b85070a1212341ae85f90e761c1c344800d0026005c26c83a1109e03fc17084fa820f0044254811f14b6041c528812f8022003400b8c97025e05540b5412f833e28f40978a14833f011c2ac8a5c825f1104097416b876e0eac0b5412f876e0eac52e825b025e05ae23c83f7095d04be00981bf02c22714602411f8952011c1db855b14a228f41f882f9140604a40b08155139e285460d8259088215bc0448c04820f12a40838a51021f0044023800d0726005c64b810f080a040c08f863b07ee10da08fc393080a0bac02383b70756003400b8c970a720e54548844b08160fcc0e782db0ca6183c196410f8022011c1d5839503ea18bc31584350396112a083c1c5037e03bc0088047086a10bc528863b07ea047a073c5db0bc22cba04cc047072a10b419b8ad48103183c0934011808e00442678a25008e00442618a55008e00442648a51008e0044261809907f20ec4077801301ce020424789e2820b011c30881070b560c1c3ac40e780220264209875f008e004426780990726130c20280e7056a289407787930352037c40b40e7802220a404c8413089d02660238011025e17cc07380990866132426784c3094e20a41dc83b70032005c2b78a2514aa0414087810b1406124450a816b024e04843078a6f17e505ae0738099086620a42b7810b140604140238011099e289409780f50986129c0b78371033e1b1c04189ce825f20a41bf81bc81cf0044414804707720edc0068013002e16b42d78429082218c431e8b2f0ade0dfc11285cb00b229741bd821d03720d9c3454011808e004407385ad165e04bc30180b90ca904be1ca804701ce16b4597841b09fa29741dc8019072604bc237837a82d300640098053064904be04c83ab0022011c07385af105215bc1db8a9102d219541eb82b7025e03141c3416981320eac008804701ce16b4597841b0b5e20a42b783b715220ee41ca8019001a0e4c00980170c662a84300816916a210bc02c80ef056a049c664824116960934044820302d607f40f9831482d3011c07385ad165e18041ca8393154218cc008841b09fa20a42b7801305e208742028a9f0d2a06640f940e7905215bc023809900220e5400c8393002610b421b86590c9e29c4073810f00a6181c30282f309fa0f5c1144011905202640238011165e0e242f084370ade29440868a25096a2142008c393008e0a4c1d8882901320ee41db8019001a004c00b85c30b7a176c008886b0b5e18fc2b7822506fe074c217805914ba0dec10e81b9056a12840938241080a0bbc14e8b5f04da022465e89bb02d2080c3ba84c1035e27da0e9c4170379004604c83930b4610b421b842314e2039c252831303a600441b18387058a0b0422e409990520e5404c840d03ae106c27e81bc83af0eac04c856f021a042c1fb83b9072a2cbc56a859b0a5a296c5128a0308c6294204cc56f080e00340098059008e0ee41d580990b2e16b42cd859f07e61964327852d14a20d9452d821105762144436845f0ef902660238395165e07fc54b8a5b01320e2c2ed822514a229742828851070a12d44e7808f144902661ca821f0456011c20d82110132297415e8a3d10a206f40eb840b13c6193c0448601138e28920ffc04707720eac1ca85d90a6614b40ff84ee8837106c02343f7808e0e4c2cb83f70bb62cba231c21108aa05040b6877c880f011c25384c3099e1324203856f144a0eac1dc839307ee165c2cd852d14b6) (ReplayFast.packedGroup 6 0x14e0458a5b01b2026c0298011008e18441ca80cd0f921f2c03682010af616743cd83a309de085c1828c510092079c55a40cd808e03342ad8a3d01de09bc51a40ef80220e7c00683d10daa19bc26d89cf00d62dba066c09b07560ee406c80cd0a590366023829301b1026e04d812900a600441cf80ef00d6310c4e740ef81de022c52d8011001a005c03686f9074631b402a81670b36035a077c09b0252014c00880d90df203bc1d18a0300d601543db806d18da1d340b380b708d103660458a5a8137026c008800d002e036421080d081c30ee41d585970b3614b2025c04b0999026e0458011008e296c50182930136109c0b58a510842071a04dc08b14b603c40238293002218441d583950df20e8c024844b14a2038410b83050b561c9c352809a81e31fcc271876081c31e743a580b30ed1026e11a82cf029a1db2045c05309ea00441ca85190116038437c845307220e8c1b08a9703ce012402a809b03e2085c078847d05ea0bf455a810481e3022c008851900a20e5454b801706c200341d1805501ae04a403580ef80220e7c5018c1b139d038627a8519011621ac02987c7061a03843d682170fe2011c3088b970e421ab439386a50f5a0bec1ca84bb07222a5c43681e710720cd411a8bbd03020cbc1a3829f009202c43af8a730ef903061db83ab08e6088c0b6409f8df20042045c0470c22027c435885b0afa134404584e50d9e32c2045c0c1013e21b41088519076e0eac0f380ef053e09ec035808b0baa11e452840ef8182027c1088047147a022c0fc40e78f620a8c40d409f85ee004437c851900a613d41cf8a3d01360e8c2af853907a2027c3698bfd14fa0de454080e5944a037e04489e28183014c2e680c101ca037c0cf40e581820a7c029886b0f8e022c15782c1057a1f6c21187ad0b7a0e2c19d883909160b52060c0e50b9a14640298011073e011c30880c10df218ac3218a3d013e2ff41e8837706ea1b5436d8aeb0d56147c29082a70a121c4438187090e3e1cf466585f910e503060298011008e1844435885b0f8e13442be85a50e3e1c9c38186eb0e2229a427287ad0436079c02b8cbd0fb629b40788245018103962e6805301bf00441cf81f6819328f4008800d024a12ac44d40c1863216fa04fc09f01921eba04fc0470c22027c40982330f3d027e10d80470c220a8c18087a91996320c534409b808e18dc1658373002214641cf83b90762157c51e855304fa2ff2045c011008e0e8c26184cf14aa022c51240998f660a8c40e4097841a092415c826104b628aa029c05304a201b4040c2510022006452d825b04c228f451a8c49074501b602383b907560a4c29a405384a2011c1dc83b707560e54036822b00a6020404b8533090e28f424a82a10c9a1f744298c7b013213bc2cd859d07d6145c3f981ef146102661dc83ab04a214cc0238487147a0944636830907720eac29980470022121c1c382590956273a04bc053008e0e4c04b408180a601b410b80470726020404bc5d91852114c12886f281030c141288011008e18441dc83ab072a14cc24383a3147a012415285ab0e4e1a9411a81e704aa13bc4e7859d0956020c1f3829880db004437c806d04a20caa036c251008e0ee41d5806d052614ca036c011008e1be422984870f6228f40368253146901b61288c6d067e0d243cf87690a6e0c24236405384a2014600886f90655007e14086a70dfd0046029801f034600440238051012e027c24382c903b2078a028c0530ade007c02884b10022011c41186410c9a20b4405833f06821ef4035877280a3014c00f804707560e54028829f0102296c52a856f0526026441184b514a22e4c56a806d08160cda040c05100a6007c1db83ab0ade0264411809b096a294423c806b04b61ef2028c0530ade007c00880470132208c04082e70c560142040c011008e0b2c3248a3b00da0392028c0991046007c008826b00a2020204dc011008e18ac32183228133004407a804680db068c02383b9076e0e5400c83b1187213245908099013605ac20683f700d601b432984a1032e0922029c01f0022014c06f80e6817b02f406081b504ca0ab206fc047072a2954258808b14b615542ad8a5d09fa28f406f84c914a22c7461289e30daa020c33789cf04b230ea06fc1a30726213c1cb8841080a03bc224878f0eb6037c2dc408b98e21b54369866f14fa2ab44f1808b010628f44e7825d025a2bec61d8a151406056452840e780a6039c00f804714aa294425884c9104503d632086470c6a193404040e7803e00440238611001a004c25a84a310461b7432086470c6a193434e882d105620bc405846b0602016407a841d0826207c410833308c206da072c4b5147103763d787dd01930a8c40c4081808e1844417882d1056202c2bd851a80a7007c0d18011008e0edc00680130762130c029805905922ba403684a101020d8c3764081808e130c00f8053002200340098059059228f40408379102102061db83b1008e130c00f805300220034009805915d201b425082c9147a0de43aa85250102102c123829308e2296c6438a508103011c2618011086e026c406863b0a462942036c0470986004431b862f0c56126421b8609062e1d6c0d6875480a7020402384c3003e004402980c90c6e03a403687a70f3e1eac0d683970f0a12643d240c98216)) (q (ReplayFast.packedGroup 6 0x6400680170332034c124811b03ea295204bc3b90026164c18783ab0a6a09bc16c406b8026011c31783b7002210941d88415093610ac20f86f90b262cbc1cf800d002e1464155809704a20664069812900d60c8410181bf03ea310c4e6409780260064105405180a200fa045c0130b262cbc2d9886306a2211c27c84f707f60a6a028c0130b262cbc2d983730022011c1db83ab072a0e4c20f8425082a11cc32a833708362a8427e805114ba294452a83fb07fa12a442787ff09f213dc1094051876e0eac239884910622aac420403f80a200fa029c5330556084452d403f8026004401f841500a500fe1b98013002200fc2c7841f084a10ac037403f80221be40098011007e105442140518022306402840818a4e093a037c3950726011c32a8aa10616012c00b800d01ae0edc1d5847300d605b4278811280a30fe402980508097005c00680d7076e0eac239804a80a7004400980470c5e0edc1d8842509360dcc00b801100260e8c02a800d083e035c1db83ab08e629545288a030952309c0e3808b061501460098011083e10ac3af87f101fa20e201fc019001a083c33e8a34802700440378051007e011c0408651081e014c1d583b9002614b420c84d70bfe2cbc2bc842707460124308828b05c902060298013008e0e542aa84fc80df014c028803f008e1964074865280a7014401f80530022011c308886510ce20542bd830100de213c1d185a700920154394875d0cbe06d45f0831d0f22091c422406f80a6219401f881500a2219c2bd8011008e1844213875d0992103c1d1884500920d04294877b01620cfc16b87c480a3004c1498046807f011c01f8293002500fe01f83ab0772004c02386370a660d9431c82d1076e0e5402884fd0bfe2cbc070847314a2071c036c1cf039a0302028c013008e00fc31b806d07720eac29983650c720b4402983950726219c3f7834706620d3c3bd8801039e2a8407080c0807f00440798013008e0e5401f84fd0aaa0dfa01fc051007e02c4009851900a6011c308886510ce21a43ae87ef0af616d415880b30e421dec36881cf0bae0d1422a816d0f89014600982d100a6011c3088395061201b42aa864d09fa219443388690eba213c2bd82b10e3e1cdc057879106c6025a01fc01300a6011c3088395007e01b42aa864d09fa014443288670eba20dc427857b05622b2c60e406d86120d0a01fc03f00a3004c0298011008e18441ca83a300921064204864f0aaa13f443288670eba13ac422403f801a005c06b8a028027004402383b707560e540068013002e01b401f84fd09b20e8c074855905da0154028806f08a60c3454b80d71522020432680c50182012e02581c7140102060368011007e01bc1c881e7072a2a5c028830d08a6014c37c8a5b0746011c27e85590102015429c80e90a02184404d849308f62e5c0ce871f016e1cdc3b180990e9d01be028806d00221be401f83a3008e0e5427e855900aa003400b806f01960ce406883f70096280a065c06d007e01bc28083b900322cd419d406f80a601b400886f914b600fc1d18047072a13f42ac808100de032c07383688197026c029806d00221be452d803f0746011c1ca84fd0ab2020429c80e90a02184415f8165008e184404c87e10fa20d4c5eb4099808e184404c85b517bd026e029806d00221be452d803f0746011c1ca84fd0ab2020428080dc80df0044036803f07460154024800d002e004c26c82ed05d2011c1ca84fd0ab214e407485010df21844326806f0f5e21c43b0885310e61f7418185b517be1cec3448be1012e1e52037c06d008e1934008803f072a13f429c80e90df2014c308806f10be0da43d8887510aa0d6c629835f0bf901be00883a300aa011c37c86110af601bc2d382b1060a1d2a037c06d008e193401f8501001a005c009801109b20e8c1ca84fd0ab2015402482ed05d20bc429c80e90e52197c037838f012f07241c3406f8e52197c38f8737008e18441c985b517ae17dc5ef82df05c60d7423f87d70e9e03fc3c38405090606c40e088f080a301b401f85010022014c37c8a5b0746011c1ca84fd0ab20204037853901d218440288547169e1e6c3da87cd0f86190c1ad8c5302221f2a040c011073e0f4436a86d30cde1b2c5f789dd0112020c5118999139100fe036801100a60e7c04087c5058600fc5e483d113361b4c3658bef073627740008083174a272201fc05310ca025c433857b00da020400886f90f560c141cf80470c22026c1b9863710d20f4436d86d30d561b2c154839b0b4e08541ad803f1739026e029809700da02043e282c300221be43d5881505461f6404d854b0abd026e029881510ce011c32983410022109c3ae87c505860e7c3bd806b03a2070c3c881a91886270a04bc06d00a602043e282c310ca004437c87ab060a1d1452d80470c221734229862b0c86190442c8869102a213c2be8c5306a61c7c393872b0e6e1bac33080970ef601ac19c827b0b32079c06784e5106e15a406585f908ae1c3204bc81506a6011c30881b307020ca415182450fb1020600886f914b60ee400c800d04a2014404b406d80da011c1ca809f0656296c040845d042213f41bf85ff06750206029806d01021f12045c06b139d01b6036825100a600441cf89cf07a20a3c5d2406d80220e8c0298011073e020c4f18bad17dd) (ReplayFast.packedGroup 6 0x296a01dc3c7015d000e4e7807700062894063803d00762a1c52a40c7946a038c63080d6810f021c4eb40b589620f4c59d8c7c8143021c063403b8782008e28980b48007000c03b8a250046297451a801f0076269401bc0911479008e5128a5d146a038c6308b1b004608f413489d6804727fc5b086d515d614141fa8b45160210e4644805f1421000e03b8a25000600645338a35004626c406980ce804700f41d08037004629241348a09171a2dfc07c86670cd21bdc34186d702de0f540d38a1d01422e2c52b40a182b6111c25e8bc30142048200cc0770006006451a80e701222692073ca2514ba034c51e40198006289451a802301ce03a4288827717120e8401e8a0316fe03e4332866917161bdc57786cb0dae05bc13e8be90e4a0f5412583f914b2129c00c83b281cf0124038809c8007000c52d40c78122263a001ca25146a031c00180e393c6005604189a4800709c40748b89074200e400180150cd21b5c4e383d4802b00e41d080130029031e51280e301ce03b451280e301ce036407182711712289452e89a3131a26ac4c885f5047a031c248899f071a265409f825302b62372073c27117120f0405c84bd01c2275c16e89e9131a0df416784b901220e344be40e384e22e2451283a10072000c07380ef01c612e42588a6281df00e41d08a4d0e4a1b5c334801596fe27f2001c271171202e400a89d707c62dfc07c82cf027e199c341800281db12e425889ed010626ba00ac4bd07820384138851117262f0c2ee8b5f002a07941f0857681d313242f183c104ee156c63a8533177611ca073c27717120e8401c823d13ae2dfc33486d70e4a27ba071cb05197503862f28cbe81bb2e6c540816f04fa03ec093407780ee296c5288a25146a09842ea84b5185e1b545918aeb0e59033e0488a48800b00141f7816f019d035e51e80d1810e278a01dc03b16c1033e5028a171772295a01dc3a1007a2f74011805d0da61b5c53e86cb0cd22a0401d817b183e2f94600821b04621aec38586e907fe15ac1ed8bf909f5014e01e83d10da62f4c53e8053173501de03b80cf0122273a007c009001d033e5288077139e289451a89a5047a12d41d08023167a03e4018c9e314062ec40188a14816f0f1405b80d680ef03444e78a2500ee033a06dca511406278c0988a1480ef01dc51a40cb896205f203bc3c30a1628f452884b506f2051c0658a5f0aaa036c4f1817d14aa02fc5998a1504fa01da06dc07101b1032e0a38379096a01242e98c2f0daa1b6c36e8b230d7e1b3434e808308b2032c313817f0376278c0bb82b2819f289451a8a3d14a2033c4d240d7878a2a3405840d181a2273c51a8a2501ae28f452e8b1d01b3020c4f140d794c2290c04189eb01a71bfc140867f0d5630da068ca3d019b033451a40cf8a5e19ac00940cd98c22692065c253059e174c1a6408b80be2e8a028c505007a01741e8808b17a60f9436a86d3050a322453e86cb087a2e6c1cc80e300a1032613e84f5199903160b7827d0e61003600685148187003411f40c1801a07ea05fc00d0e8102e600682cc816f00342e040b5801a2f3a059c00d151d02c600683bc8037003400d40af8a8209f4635409f81b619b201ac00d0082078413785ed18ee00d204dc00d194902660138ba4812f1b245bb408b97fe0f42040c28117a501fe3698a7d18b901ee1e886d50da62c8c575846708ca23fc2904043801a17b40f08c7705220a54076804280df1b5413e8c8b074d01b61b68adf053901ae00680330bda2d240f0822f00fe01ec11f801b0b920f7c61440578072111c36184bf15ca05bc1fc807315ba2f9202ac05d00460e8436a86d314fa1b2c5408b9b183e2f940c382830a7a0a140718231074e2f6c02a404f80ba008c01c83a10daa1b4c36b8a7d0d9619a45408b9b183e2f94027821b06b2038c118869f0d761a4c38584fb09a60e9c5f8843f0309015634f843f1971014e5e4821b0742061c5c0830302f101460c286930dca0ffa025c447177d011e00683ba8007030c00180be807f2eac5b44019801a0dac65286b0802f003411082270035004e1d0858a8023016c1ab8bf8801b003400c80470022004c00b86f9084a18ec317841f00a202d40ea80990411005e00b8579007e14641aa804b10b5014600b805110be161c41e4051802e16142c188348097005c00980110b0e107c41c403f8022004c1d18055002e15e41dc83ab072a00fc52d85330a5a07541f48205083e1094025806f017201b201fc0470526296a00bc013008e00fc00b863f0c76205a00bc03f0026004402383b9076e0eac006801700a2015c035864b083e11cc09d80d70096073c0b6805280d700fc40d801300220edc1d5841f084a11cc4068aab1021015e0098011008e0edc1d583b1084a192431788111036107c20a8473101a100c24d845b149d0146009842b002100fe01f82fd05fe004c008809f08561d2a01fc03f00d6011c00984b700220ee400c82930712176c20f841500a2015c04040518026011c31483b70c7a0ec424d863b044a0dfc1b9805114ba29541bd82af01160322035c013096e11da028c0130b1a12dc02383550bb214ac19d8326807f004c008804707720edc1d5803f0b262cbc02884250c5e172c20f847300d6296c04b80b501330edc1d880130022105424d841f08560ee42c98b2f0b96))) (q (q (ReplayFast.packedGroup 6 0x2bdc29084dd03da30e2002ca5100c2001404780d700c20014009801500260034005805d010a054c5bd89e4802715bc005805d001a054c5bd803d016e1c5413e83a900ea19ec53e86b90da62fa41e78bcd07f2129c5858a56801b01840028013001600dc1d08991133600344ca8021002b021400a4021814610fc09b803d0116046433c8513151626a2006c085001a0052009c00b00ba032401e815317a609f405b400b80c20014047856f001500360308005074200dc4c8814d0baa004c4d184c50a32054c05789a9001a1bc425984ed1269004e21d84a916823092005c061000a02144f18061000a024c005400d93461bc44d5400b8026003400580211486068c01c8a4b00aa0f4201cc051145d0086009800d148614e400381a3146a013c64c8bcd149a1bc4523401394a228d40058257019e0f4436a8aeb007a020403d400b801a001c0a98a3d14b62dbc005838304fa2a0433d866901e50036047899f00de2682003c06d012628940068049000e00dc03c400d800e01b40488996800f001c0108013001a2c6c04340138042001c009803700ed0086010800d0141008600380570d22003400980fb004200e404189de8073262c200899c8043001c00ec1a301cd00360038cab14fa1b62003ca250126004c003804d1449001e01e801d014600e402f801300d600840068a4107a2061c02986d5000e07a40f5851c801b01ac00e80a301f6289400980390a32003409a8097148d01ae512808f0026266a006c1610782003202bc01301dd00360ee83c500ae0034576403981f600e403680d1012201ac0788b8d136101ae65586790d1e05cc1e081a300c2000c5e3812900d6033a036c013147901ae0518cb7022900e6512801d0072024c009804d810a277201cc1350146025c0498013147e03ec0b08013078214441388b6f1476002c5af8aec803b28940098037012627f2009c013144a007458d80ce803b26940268083003a0f4436d86ab002628945a6827d0072276401e8081018d013600e83d10da629f40098a2519561b5457586db0d5600e44d28719169a08ac041827d04b62cb408e89e6803b007401c8a5b0092004c14f80d2803b007450a40398026039a00ec013003a039c4f1806b0106269a00ec013144a0a7c0308071007a32ac0b986790cf629f434786b90da62fa41fc80cf014604ac5c78a89022a000c21c831b01020f3c253826d16522d245a583b50a2601b424e8a64802703ec0b0808f0782004c38a80f48027007407d8161011e0f0401b804d00721c54009403998c200e2026c0fb011e0134042898c809b0f4436986cb14fa00f40408b9b17d22ddc0b783f901d2268a00ec0fb02c20f0438a8a5b010a03ec0b0808f16de007402689db18be2632026c0fb04e205845b7800b0a22125a01cc0210072028c02f8b610daa1b4c36b8bc9000e1b2c3348be5009a03dc26a821900be040432e86e70e1613ec2828c891722110c1ff40fb80ba2942067c0371405017606b80cf00ba2854605808b8d1e140c04540cf819e28f206dcc611319033e06d80ce80f705342ea8b53074a01ea07cc5070bdd03d64ca8c61141d03ce6018a3481b70184002808f00df00f40408061000a068c07989a480bb036c02e803700c2001404289d480bb00dc4fa803d00ba10fc1e8806f17a5036e06d80f5006e020c4ea40f5806e27fc01b801393260f4436b8669002628d206dc061000a023c0d180db006e03cc1e886d314fa1ccc02a89f881e70f440278a34810f00dc04340f1806e282204bc03d012d03be01b89fe81b700dc4c940ab8156327a01bc037186a00dc1e0816301da00dc0b183c10e2a00dc04280da81db1c5407340e996ce26a206dc3c101b5039e030800281b7319c06a81a10d3100de0308037000a023c2b740d780c2024c00240d380d6027201bc037019f018400280c9810a278a01bc03714a1031e5968a18806f0184002808f00c200140498061000a031c0648a35147a00dc1e886d314fa1bfc52e40c9947a03241e886d30dae29f433486ff180626ca064c1a30a72033c1e885390da6013c53e86cb135a2a040648bee819f068c5e6804f1349031e030815d000902be37f80af0cf102de5958714815f2bac648407f8d1e045200ac3a1131900160018005139e2944512801500fe30ba00ac28d144a294400a8c871632277a01bc03d18662f4a00aca5b144a005452884b500e20f0c5bd8129006e024451e80af01b602fc0be8a54815f09e40198042806f142c1e18a25007a01c42b7809d17ba2dcc2ab8a5509d2139c05b40159632278a002c015000a273c01b8a2480f3265c58d89f480ef2c6c4ff403793c6294452e8b1d006e12d41e986d314fa2e6c0b7805d0daa322421c86d70cd200f45148a15176e26945fb8a02800b005400289ce8063011400d4005800a294451280310742295466089e2800b00145288031944a29744d2809113c62c7451e400588fe289402483a10072294429786d70cd22fdc018800513c900560018077139e28945288015096a08f41e986d516461c3c6438a3a802b294452e8015144a12d401c852f0daa1b4c36b86cb0cd2307c5fb806b0d6e281452b843b00f2285c0ba808a80f30784019815701521c5400d83ad00f22a6203bc003139e005403b8a250072294429786d70cd22fdc52e8a030e262c4450a407780d6) (ReplayFast.packedGroup 6 0x19d451280670ce619b43378089093e1b541e98c65184a129c008800f93c6297c52a801914b90016005802d0009002612e8c42800b000400580070012004c01e8005073e28f4501800d04ba009452e8ba1170a19b40b78a7d150209f45a38015144a043400b844d02aa2d94056831f0472003a00bca1514ea01a41e48a54802b00941ee801d14aa1b0c52f401380120004003802f001600141cf80df147a280c4f18a2504ba009457d80410ae619cc338866f096212e424f86ab0d0a295452f8b03088e004c52e8b83007613740c9819503c208e405d801a8027010401781910d86012c0c9807d032a03ac11c801700b2077c5a840098002002c0118a3d14a2280c006825d0296009400a8a5d184e19b40098a550a26129c0048a5e800b002c51e80051405008e01180e48003000452d401f829e2942000c007000209d411d8027005e07842f6869705120a1c5938c77008a0bcc05380c0800328f400080270052000c0ac88e28003007c0148007004e14e40158001006a020401b4029804e007c29c8007005200d61cf810b005e07842f68b4904de00d463b836719922fea014c00b005200e40a78a388073009c00f800707a21b4c53e86ff006f00d44f14029801628f412c8c42804f009c501800b029200a2019c3cb0165009e0058027005b05245014027804e002c50180250057002c031866f0daa19b453e801f077e28f437f89e301be289401f8c7114be29542b3844701c20f1c1f6850d016100a6003800b125a280c012809f00c5009e0118a251406294401580de8047002c5018afb0cde1b546178a50803f007c0138a5c803f296c0148007005e0efc52e8a3d052e278c00f8a25021a00b4501815f0046319c0558c96805b002c12c8007013e2e8200fc007052e278c01e800b013629541ee801e8053296c014800714ba294400f802b8016001c04f814a803f007c501402994b62974003829713c5009e14680068047132c650850f07ea178c2f282d30b6210c200fc02f04de010a00bc01709b1001e0058a350046001c5288027003e097c51280950ade0262011c007005228940158027170e285422681a5134a00f40ac8a03027a2bec1ee8b850cde05bc36a802314b62da40238a5e80472bec33786d50ce21a14339849f14aa19b409e845500b6098c5b4802314be1b0c52e402b800e00a411e89e2805300a412f80988053001c1d080951349001e0038a3c80472fe45c18c8f0b6e137c270802b014a00a2003c00b146a136c3368a7d00461bfc12a80cd13c6001c528867501122892003c00b146a136c011866d14fa1bfc4f180cd0cde1b54003802d14b602e401b8a54805b115426d866d14fa1bfc4f1804104aa009c5d2839f0cde1b541e986730d56127c02d851917f22e0c647855f0b6e137c270802b011228940198a0307ea042c0168b03113d00de63880e48067095426d8673093e2e0c27084df191e16dc33786d518e20f4c33886850d56009c09e80a5017900ae1ec86e08047001c52e401f896a0514637400d84ba1bfc14086790cfe19bc57586ab00ce323c1a082a8800b00940024007800e000c0058a35147a278c01383af09b62694339866f00821aac36a800d14a2090c5128c7114aa026c52d8573000a12e41cf8a5f03221b0c0b7801f140600866498a9e803f285452d8a3d09b619b434686730d5604cc18d865b169900360058a3d146a001c4f18255075e090c33a8a24800f28d4006803d001628f41d784db04aa2694339866d0d8229f45cd816f000e296c04d8a55155a2ddc5128a1509960354086844d02aa037450181db06360dcc0a4834a800f28f41d784db0cda29f42898b9b02de00f403a827d0d9619cc35589a504aa009c29c85190ae6129c0038a55088e0f14397854e800f129c53e8b9b02de00f403a827f06b2001c5568b77045a289450a82ad021a0554541400d801a294200ec4b900c900360068a3c802b12a4613400d8016003451a84db002a19b452f8a5509860062004c6050011006630285130011005612a8027002712cc032400d801612a42ba8a348017000c4e74009807a29f43658075018a2e6a003c6cb007a120424281830d6a03e41ce400584ba2e92001c0050012000c0198273175202442b78006800701840018093001328f400483a101c6004c00280610016023c0018a25001a0f0401b87150252056c52e8a5b1406285437f8b4902e6028c33c831b00fd004e00580d9001a002c0478a25003e2972006c00500c2002c0478a250006020c006809b16f6278c52a812901950036005808f14b600140308003144a0f040068c7313b202d401189e0801b01840018a25007a2cb413e86a700e9002e2b78009800e0024512800b00390026004804d000a001c0ad800d011e0f04076400d800a001c0ad83c10e2a018400680850005003600480db13b5002651e800d00120014003815b16f6146403880610032056c226827101862bfc0c583ca801b0014003815b001200ac0048007000a00f4038809d02b6113417c808f078202fc5bd827115fe13cc0b780730cf629f433486d3001a0f344d18cbb146500364d58cbb146d002600283c1000e056c38a8008801731cc002400994b60014003815b089a00f41e886d314fa01cc0b78121001212b412881230d962fbc27a86d515d6018400183c1099611d423c83f30b9a)) (q (ReplayFast.packedGroup 3 0x2894508818913f90036000800b04b22c32004c143011a2892002ca51001600040a78b63001500064d280050002025451240018012002c0008005000e08ec28c802f133219b453e8a8104fa2db4133869719022c9a004c92d000b28f40028007000600440048129005e29440f088e3040e02a418f810900610026008800b00020974002800900ce0e7c336866f14fa1b541e984a7001a02244f18b9b02de294408584451942057c0c681da801b0014005800104ba00241cf80670cde1b541e984a70cda28945b48c71002601c4006800e8027097403386730d56278c0208020802300440058455003d0046005800104ba) (q (ReplayFast.packedGroup 2 0x2f2c001800107420f440058b0d0742001c0f386d30dae29f433486fc800700045e5800100161c6c006800300122792001c0050016001c0078143144a000c09c89d9089a0544146803280070014001818911c5003e005800f144a02340a489d4801f050c005400d8002002c38d8005001a27740a181390292) (ReplayFast.packedGroup 0 0xc5e580008007002c0008be70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18139 : (runProg 6 (evenMask 217) (s18139,get4 s18139 0) p18139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h52 h56 h72 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6553 u34 34) u52 52) u98 98) u116 116)
  have u89 := (R (R (R (R Z6554 u34 34) u52 52) u98 98) u116 116)
  have u59 := (R (R (R (R Z6555 u34 34) u52 52) u98 98) u116 116)
  have u123 := (R (R (R (R Z6556 u34 34) u52 52) u98 98) u116 116)
  have u35 := (R (R (R (R (R Z7737 u34 34) u52 52) u98 98) u99 99) u116 116)
  have u40 := (R (R (R (R (R Z7744 u34 34) u52 52) u98 98) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have good : Claims4 f s18139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R (R Z7251 u34 34) u98 98),Z924,Z924⟩,(R u108 Z2197 108),Z3240⟩,⟨⟨(R Z352 u69 69),Z4919,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1158,Z2386,Z3390⟩,⟨⟨Z593,Z5119,Z593,Z593⟩,(R u27 Z1401 27),(R (R Z2646 u99 99) u123 123),Z3780⟩,⟨⟨Z739,Z5688,Z739,Z739⟩,Z1631,(R u57 Z2950 57),Z4184⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),(R (R Z7407 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2264 108),Z3277⟩,⟨⟨Z406,Z5029,Z406,Z406⟩,Z1202,Z2432,Z3486⟩,⟨⟨(R Z666 u69 69),Z5159,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),(R (R Z2779 u38 38) u56 56),Z3859⟩,⟨⟨Z776,(R (R Z6842 u34 34) u98 98),Z776,Z776⟩,(R u40 (R u35 Z1825 35) 40),Z2998,Z4276⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4624,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),(R (R Z7650 u34 34) u98 98),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u37 Z2291 37),Z3304⟩,⟨⟨Z484,Z5072,Z484,Z484⟩,(R u72 Z1241 72),Z2465,Z3603⟩,⟨⟨Z684,Z5184,Z684,Z684⟩,(R u30 Z1516 30),(R (R Z2830 u39 39) u56 56),Z3891⟩,⟨⟨Z806,(R (R Z6928 u52 52) u116 116),Z806,Z806⟩,(R u101 Z1940 101),(R u121 Z3137 121),Z4344⟩⟩,⟨⟨⟨Z247,Z4692,Z247,Z247⟩,⟨(R u30 Z1113 30),(R (R Z7838 u52 52) u116 116),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2348,Z3339⟩,⟨⟨(R u27 Z522 27),Z5095,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1364 27),Z2559,Z3713⟩,⟨⟨Z712,Z5255,Z712,Z712⟩,(R u91 Z1584 91),(R Z2909 u104 104),Z4112⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7132 u34 34) u98 98),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z2112,Z3196,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R (R Z7287 u52 52) u116 116),Z930,Z930⟩,(R u108 Z2251 108),(R Z3259 u123 123)⟩,⟨⟨(R u72 Z384 72),Z4967,(R u72 Z384 72),(R u72 Z384 72)⟩,(R u85 Z1176 85),Z2398,Z3434⟩,⟨⟨Z605,Z5132,Z605,Z605⟩,(R u91 Z1421 91),(R u37 Z2708 37),Z3789⟩,⟨⟨Z752,Z5700,Z752,Z752⟩,(R Z1654 u94 94),(R u57 Z2955 57),Z4212⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4576 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R Z7483 u52 52) u116 116),Z985,Z985⟩,(R u108 Z2268 108),Z3291⟩,⟨⟨(R u65 Z437 65),Z5059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1225 u8 8) u56 56),(R u40 Z2437 40),Z3546⟩,⟨⟨Z671,Z5164,Z671,Z671⟩,(R u30 Z1503 30),Z2795,Z3863⟩,⟨⟨Z783,(R (R Z6846 u34 34) u98 98),Z783,Z783⟩,(R u101 Z1889 101),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4292⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7682 u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z2307 101),Z3308⟩,⟨⟨Z498,Z5078,Z498,Z498⟩,(R u72 Z1246 72),(R u108 Z2473 108),Z3620⟩,⟨⟨(R u30 Z688 30),Z5190,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u30 Z1520 30),Z2840,Z4056⟩,⟨⟨(R u72 Z811 72),(R (R Z6972 u34 34) u98 98),(R u72 Z811 72),(R u72 Z811 72)⟩,(R u101 Z2000 101),(R u121 Z3150 121),Z4360⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4708,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u85 Z1124 85),(R Z2355 u38 38),Z3353⟩,⟨⟨(R u91 Z550 91),Z5100,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1380 91),Z2585,Z3724⟩,⟨⟨(R Z721 u94 94),Z5347,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u91 Z1591 91),(R u57 Z2923 57),Z4128⟩,⟨⟨Z884,(R (R Z7136 u34 34) u98 98),Z884,Z884⟩,(R (R Z2141 u34 34) u44 44),(R Z3206 u94 94),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z7333 u34 34) u98 98),Z934,Z934⟩,(R u108 Z2255 108),Z3264⟩,⟨⟨(R u72 Z391 72),Z4986,(R u72 Z391 72),(R u72 Z391 72)⟩,(R u85 Z1187 85),(R Z2406 u39 39),Z3446⟩,⟨⟨Z612,Z5136,Z612,Z612⟩,(R u91 Z1425 91),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨⟨Z765,(R (R Z6754 u34 34) u98 98),Z765,Z765⟩,(R Z1658 u94 94),(R u121 Z2975 121),Z4236⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4592,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R (R Z7525 u34 34) u98 98),Z1003,Z1003⟩,(R u108 Z2272 108),Z3296⟩,⟨⟨Z459,Z5064,Z459,Z459⟩,Z1231,(R u40 Z2444 40),Z3572⟩,⟨⟨Z675,(R Z5174 u56 56),Z675,Z675⟩,(R u30 Z1507 30),Z2802,Z3874⟩,⟨⟨Z790,(R (R Z6878 u52 52) u116 116),Z790,Z790⟩,(R u101 Z1894 101),(R (R Z3100 u116 116) u123 123),Z4308⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4660 u56 56),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1095,(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116),Z1095,Z1095⟩,(R u101 Z2317 101),Z3312⟩,⟨⟨Z506,(R Z5084 u56 56),Z506,Z506⟩,(R Z1331 u25 25),(R u57 Z2490 57),Z3663⟩,⟨⟨Z698,Z5196,Z698,Z698⟩,(R u27 Z1554 27),Z2856,Z4072⟩,⟨⟨(R u72 Z818 72),(R (R Z6998 u34 34) u98 98),(R u72 Z818 72),(R u72 Z818 72)⟩,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R u30 Z3173 30),Z4380⟩⟩,⟨⟨⟨Z300,Z4724,Z300,Z300⟩,(R u85 Z1131 85),Z2374,Z3375⟩,⟨⟨(R u91 Z558 91),Z5107,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1390 91),(R Z2592 u98 98),Z3750⟩,⟨⟨Z725,Z5516,Z725,Z725⟩,(R u91 Z1598 91),(R u121 Z2932 121),Z4148⟩,⟨⟨Z896,(R (R Z7178 u34 34) u98 98),Z896,Z896⟩,Z2150,(R Z3210 u94 94),(R Z4456 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z951 27),(R (R Z7360 u34 34) u98 98),(R u27 Z951 27),(R u27 Z951 27)⟩,(R u108 Z2260 108),Z3270⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4999,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,Z1193,Z2427,Z3470⟩,⟨⟨Z643,Z5149,Z643,Z643⟩,(R u91 Z1429 91),Z2753,Z3835⟩,⟨⟨Z772,(R (R Z6789 u52 52) u116 116),Z772,Z772⟩,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R u121 Z2979 121),Z4252⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4608 u56 56),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1018,(R (R Z7646 u34 34) u98 98),Z1018,Z1018⟩,Z2276,Z3300⟩,⟨⟨Z478,Z5068,Z478,Z478⟩,(R u72 Z1237 72),(R u40 Z2455 40),Z3578⟩,⟨⟨(R u30 Z679 30),(R Z5179 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,(R u30 Z1512 30),Z2806,Z3882⟩,⟨⟨(R Z801 u8 8),Z6911,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1899 101),(R u57 Z3112 57),Z4324⟩⟩,⟨⟨⟨Z191,Z4676,Z191,Z191⟩,⟨(R u30 Z1109 30),(R (R Z7762 u34 34) u98 98),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2332,Z3316⟩,⟨⟨Z510,Z5088,Z510,Z510⟩,(R (R Z1355 u89 89) u94 94),(R u121 Z2529 121),Z3692⟩,⟨⟨Z704,Z5244,Z704,Z704⟩,(R u27 Z1570 27),Z2894,Z4088⟩,⟨⟨(R u72 Z823 72),(R (R Z7058 u34 34) u98 98),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u57 Z2070 57),Z3186,Z4404⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4910,(R u72 Z331 72),(R u72 Z331 72)⟩,Z1140,Z2379,Z3384⟩,⟨⟨Z576,Z5112,Z576,Z576⟩,(R u27 Z1397 27),(R u35 Z2613 35),Z3758⟩,⟨⟨Z731,Z5593,Z731,Z731⟩,(R u30 Z1620 30),Z2946,Z4164⟩,⟨⟨Z914,Z7203,Z914,Z914⟩,Z2170,(R Z3233 u59 59),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4500 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R (R (R Z7253 u34 34) u52 52) u98 98) u116 116),Z926,Z926⟩,(R u108 Z2203 108),Z3241⟩,⟨⟨(R u72 Z380 72),Z4925,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1167,Z2388,Z3413⟩,⟨⟨(R u108 Z598 108),Z5122,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u27 Z1402 27),Z2700,Z3784⟩,⟨⟨Z742,Z5693,Z742,Z742⟩,Z1642,(R u57 Z2951 57),Z4188⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),(R (R Z7424 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2265 108),Z3280⟩,⟨⟨(R u1 Z411 1),Z5030,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1206,Z2433,Z3508⟩,⟨⟨(R Z668 u69 69),(R Z5161 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1496 u89 89) u94 94),Z2790,Z3860⟩,⟨⟨Z777,(R (R Z6843 u34 34) u98 98),Z777,Z777⟩,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z3052,Z4280⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4628,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),(R (R Z7674 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z2294 37),Z3305⟩,⟨⟨Z485,Z5074,Z485,Z485⟩,(R u72 Z1243 72),(R u108 Z2467 108),Z3613⟩,⟨⟨(R u30 Z685 30),(R Z5187 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,(R u30 Z1517 30),Z2834,Z3946⟩,⟨⟨Z807,(R (R Z6936 u34 34) u98 98),Z807,Z807⟩,(R u101 Z1941 101),(R u121 Z3138 121),Z4348⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4696 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,(R (R Z7845 u52 52) u116 116),Z1114,Z1114⟩,(R Z2351 u38 38),Z3341⟩,⟨⟨(R u27 Z531 27),Z5096,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1372 27),(R (R Z2562 u34 34) u52 52),Z3716⟩,⟨⟨Z715,Z5327,Z715,Z715⟩,(R u91 Z1585 91),(R (R Z2910 u104 104) u116 116),Z4116⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R Z7133 u34 34) u52 52) u98 98) u116 116),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2117,Z3198,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4516,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z7301,Z931,Z931⟩,(R u108 Z2252 108),(R Z3260 u123 123)⟩,⟨⟨(R u72 Z385 72),Z4980,(R u72 Z385 72),(R u72 Z385 72)⟩,(R u85 Z1177 85),Z2401,Z3437⟩,⟨⟨(R u108 Z606 108),Z5133,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u91 Z1422 91),(R u101 Z2729 101),Z3792⟩,⟨⟨Z754,Z6736,Z754,Z754⟩,(R Z1655 u94 94),(R u57 Z2956 57),Z4216⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4580,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z7502 u34 34) u98 98),Z989,Z989⟩,(R u108 Z2269 108),Z3292⟩,⟨⟨(R u65 Z441 65),Z5060,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1226 u8 8) u56 56),Z2438,Z3550⟩,⟨⟨Z672,Z5165,Z672,Z672⟩,(R u30 Z1504 30),Z2797,Z3864⟩,⟨⟨Z784,(R (R Z6847 u34 34) u98 98),Z784,Z784⟩,(R u101 Z1890 101),(R (R (R Z3077 u44 44) u52 52) u59 59),Z4296⟩⟩,⟨⟨⟨Z161,Z4648,Z161,Z161⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7683 u52 52) u116 116),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2310 101),Z3309⟩,⟨⟨Z499,Z5079,Z499,Z499⟩,(R u72 Z1247 72),(R u108 Z2474 108),Z3642⟩,⟨⟨Z689,Z5191,Z689,Z689⟩,(R u30 Z1521 30),Z2841,Z4060⟩,⟨⟨(R u72 Z814 72),Z6979,(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R Z2009 u99 99) u104 104),Z3155,Z4364⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4712 u56 56),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u85 Z1125 85),Z2367,Z3359⟩,⟨⟨(R u91 Z554 91),Z5101,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1381 91),(R (R Z2588 u98 98) u116 116),Z3739⟩,⟨⟨(R Z722 u94 94),Z5349,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u91 Z1592 91),(R u57 Z2926 57),Z4136⟩,⟨⟨Z887,(R (R Z7159 u52 52) u116 116),Z887,Z887⟩,(R (R Z2143 u34 34) u44 44),(R Z3207 u94 94),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4532,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z7356 u34 34) u98 98),Z935,Z935⟩,(R u108 Z2256 108),Z3265⟩,⟨⟨(R u72 Z393 72),Z4994,(R u72 Z393 72),(R u72 Z393 72)⟩,(R u85 Z1188 85),Z2414,Z3463⟩,⟨⟨Z621,Z5137,Z621,Z621⟩,(R u91 Z1426 91),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨⟨Z768,(R (R Z6760 u52 52) u116 116),Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2976 121),(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u52 52),(R (R Z7526 u34 34) u98 98),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2273 108),Z3297⟩,⟨⟨Z471,Z5065,Z471,Z471⟩,Z1232,(R u40 Z2449 40),Z3574⟩,⟨⟨Z676,Z5175,Z676,Z676⟩,(R u30 Z1509 30),Z2803,Z3875⟩,⟨⟨Z793,(R (R Z6879 u52 52) u116 116),Z793,Z793⟩,(R u101 Z1895 101),Z3105,Z4312⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4664,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u30 Z1106 30),(R (R Z7756 u34 34) u98 98),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u101 Z2320 101),Z3313⟩,⟨⟨Z507,Z5085,Z507,Z507⟩,Z1347,(R u57 Z2499 57),Z3689⟩,⟨⟨Z699,Z5235,Z699,Z699⟩,(R u27 Z1560 27),Z2858,Z4076⟩,⟨⟨(R u72 Z820 72),Z7024,(R u72 Z820 72),(R u72 Z820 72)⟩,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R u30 Z3174 30),Z4384⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4728,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z1133,Z2376,Z3378⟩,⟨⟨Z560,Z5108,Z560,Z560⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2593 u98 98) u116 116),Z3752⟩,⟨⟨Z726,Z5526,Z726,Z726⟩,Z1606,(R u121 Z2933 121),Z4152⟩,⟨⟨Z898,Z7182,Z898,Z898⟩,(R u108 Z2155 108),Z3211,Z4460⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4548,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),(R (R Z7384 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2261 108),Z3271⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z5003,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,Z1194,Z2429,Z3472⟩,⟨⟨Z647,Z5154,Z647,Z647⟩,Z1447,Z2771,Z3840⟩,⟨⟨Z773,(R (R Z6819 u34 34) u98 98),Z773,Z773⟩,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R u121 Z2980 121),Z4256⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4612,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,(R (R Z7647 u34 34) u98 98),Z1027,Z1027⟩,(R u37 Z2278 37),Z3301⟩,⟨⟨Z480,(R Z5069 u56 56),Z480,Z480⟩,Z1238,(R Z2458 u44 44),Z3579⟩,⟨⟨(R u30 Z681 30),Z5180,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 Z1513 30),Z2817,Z3883⟩,⟨⟨(R Z803 u8 8),Z6917,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1901 101),(R u57 Z3118 57),Z4328⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4680 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1110 30),(R (R (R (R Z7763 u34 34) u52 52) u98 98) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2341,Z3317⟩,⟨⟨Z511,Z5090,Z511,Z511⟩,(R (R Z1356 u89 89) u94 94),Z2537,Z3694⟩,⟨⟨Z706,Z5245,Z706,Z706⟩,(R u27 Z1571 27),Z2900,Z4096⟩,⟨⟨Z826,(R (R Z7085 u34 34) u98 98),Z826,Z826⟩,(R u57 Z2076 57),Z3187,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4913,(R u72 Z332 72),(R u72 Z332 72)⟩,(R Z1147 u94 94),Z2380,Z3385⟩,⟨⟨(R Z588 u44 44),Z5113,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u27 Z1398 27),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨⟨Z732,Z5599,Z732,Z732⟩,(R u30 Z1621 30),(R u57 Z2947 57),Z4172⟩,⟨⟨Z918,(R (R Z7205 u34 34) u98 98),Z918,Z918⟩,(R u35 Z2181 35),(R Z3234 u59 59),Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4504,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R (R Z7254 u34 34) u98 98),Z927,Z927⟩,(R (R Z2222 u99 99) u123 123),Z3245⟩,⟨⟨(R u72 Z381 72),Z4939,(R u72 Z381 72),(R u72 Z381 72)⟩,Z1168,Z2389,Z3415⟩,⟨⟨(R u108 Z600 108),Z5129,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u27 Z1403 27),(R u37 Z2703 37),Z3786⟩,⟨⟨Z747,Z5695,Z747,Z747⟩,Z1651,(R u57 Z2952 57),Z4192⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),(R (R (R (R Z7449 u34 34) u52 52) u98 98) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2266 108),Z3283⟩,⟨⟨(R u1 Z415 1),Z5057,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,Z2434,Z3512⟩,⟨⟨(R Z669 u69 69),Z5162,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u30 Z1501 30),Z2792,Z3861⟩,⟨⟨Z778,(R (R (R (R Z6844 u34 34) u52 52) u98 98) u116 116),Z778,Z778⟩,(R u37 Z1885 37),(R (R (R Z3073 u44 44) u52 52) u59 59),Z4284⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z7675,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2299,Z3306⟩,⟨⟨Z488,Z5075,Z488,Z488⟩,(R u72 Z1244 72),(R u108 Z2468 108),Z3616⟩,⟨⟨Z686,(R Z5188 u56 56),Z686,Z686⟩,(R u30 Z1518 30),Z2837,Z3954⟩,⟨⟨(R u72 Z808 72),Z6940,(R u72 Z808 72),(R u72 Z808 72)⟩,(R u101 Z1998 101),(R u121 Z3143 121),Z4352⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4700,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u30 Z1115 30),Z7846,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R Z2353 u38 38),Z3351⟩,⟨⟨(R u91 Z544 91),(R Z5098 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z2565 u34 34) u52 52),Z3719⟩,⟨⟨(R Z718 u94 94),Z5328,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u91 Z1586 91),(R (R Z2911 u104 104) u116 116),Z4120⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7134 u34 34) u98 98),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z2138 u34 34) u44 44),Z3201,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4520,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R (R Z7303 u52 52) u116 116),Z932,Z932⟩,(R u108 Z2253 108),(R Z3262 u123 123)⟩,⟨⟨(R u72 Z387 72),Z4983,(R u72 Z387 72),(R u72 Z387 72)⟩,(R u85 Z1178 85),(R Z2403 u39 39),Z3441⟩,⟨⟨(R u108 Z609 108),(R Z5134 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u91 Z1423 91),(R u101 Z2732 101),Z3810⟩,⟨⟨Z757,(R (R Z6738 u34 34) u98 98),Z757,Z757⟩,(R Z1656 u94 94),(R u121 Z2973 121),Z4224⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z7509,Z1000,Z1000⟩,(R u108 Z2270 108),Z3293⟩,⟨⟨(R u65 Z443 65),Z5061,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1227 u8 8) u56 56),Z2439,Z3564⟩,⟨⟨Z673,Z5171,Z673,Z673⟩,(R u30 Z1505 30),Z2800,Z3866⟩,⟨⟨Z787,(R (R Z6874 u52 52) u116 116),Z787,Z787⟩,(R u101 Z1891 101),(R u108 Z3090 108),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4652,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7684 u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z2311 101),Z3310⟩,⟨⟨Z501,Z5081,Z501,Z501⟩,Z1307,Z2477,Z3645⟩,⟨⟨(R u30 Z690 30),Z5192,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u30 Z1526 30),Z2853,Z4064⟩,⟨⟨Z815,(R (R Z6996 u34 34) u98 98),Z815,Z815⟩,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3158,Z4368⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4716 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u85 Z1127 85),Z2368,Z3372⟩,⟨⟨(R u91 Z555 91),Z5103,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1387 91),(R (R Z2590 u98 98) u116 116),Z3743⟩,⟨⟨(R Z723 u94 94),Z5358,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u91 Z1596 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4140⟩,⟨⟨Z892,Z7166,Z892,Z892⟩,(R u108 Z2144 108),(R Z3208 u94 94),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R (R (R (R Z7358 u34 34) u52 52) u98 98) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2257 108),Z3267⟩,⟨⟨(R u72 Z396 72),Z4996,(R u72 Z396 72),(R u72 Z396 72)⟩,(R u85 Z1189 85),Z2418,Z3465⟩,⟨⟨Z639,Z5139,Z639,Z639⟩,(R u91 Z1427 91),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨⟨Z770,(R (R Z6769 u34 34) u98 98),Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2977 121),Z4244⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4600,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1013 u52 52),(R (R (R (R Z7527 u34 34) u52 52) u98 98) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2274 108),Z3298⟩,⟨⟨Z472,Z5066,Z472,Z472⟩,(R u72 Z1233 72),(R u40 Z2450 40),Z3575⟩,⟨⟨(R u30 Z677 30),Z5176,(R u30 Z677 30),(R u30 Z677 30)⟩,(R u30 Z1510 30),Z2804,Z3880⟩,⟨⟨Z796,Z6901,Z796,Z796⟩,(R u101 Z1896 101),(R u57 Z3106 57),Z4316⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4668,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1107,(R (R (R (R Z7759 u34 34) u52 52) u98 98) u116 116),Z1107,Z1107⟩,Z2329,Z3314⟩,⟨⟨Z508,Z5086,Z508,Z508⟩,Z1353,(R u57 Z2503 57),Z3690⟩,⟨⟨Z701,Z5241,Z701,Z701⟩,(R u27 Z1565 27),Z2887,Z4080⟩,⟨⟨(R u72 Z821 72),(R (R Z7043 u34 34) u98 98),(R u72 Z821 72),(R u72 Z821 72)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u30 Z3178 30),Z4388⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4732,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1134,Z2377,Z3380⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,Z1394,Z2594,Z3756⟩,⟨⟨Z728,Z5529,Z728,Z728⟩,(R u30 Z1608 30),(R u121 Z2940 121),Z4156⟩,⟨⟨Z901,(R (R Z7184 u52 52) u116 116),Z901,Z901⟩,(R u108 Z2156 108),Z3219,Z4464⟩⟩⟩,⟨⟨⟨⟨Z35,Z4552,Z35,Z35⟩,⟨(R u91 Z967 91),(R (R Z7392 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2262 108),Z3274⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z5021,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,Z1199,Z2430,Z3475⟩,⟨⟨Z656,Z5156,Z656,Z656⟩,(R (R Z1473 u21 21) u25 25),(R (R Z2776 u38 38) u56 56),Z3854⟩,⟨⟨Z774,Z6824,Z774,Z774⟩,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R u121 Z2981 121),Z4264⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4616,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1029,(R (R (R (R Z7648 u34 34) u52 52) u98 98) u116 116),Z1029,Z1029⟩,(R u37 Z2281 37),Z3302⟩,⟨⟨Z481,Z5070,Z481,Z481⟩,(R u72 Z1239 72),(R u108 Z2462 108),Z3589⟩,⟨⟨Z682,Z5181,Z682,Z682⟩,(R u30 Z1514 30),Z2819,Z3884⟩,⟨⟨Z804,(R (R Z6922 u34 34) u98 98),Z804,Z804⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4332⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4684,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,(R (R (R (R Z7764 u34 34) u52 52) u98 98) u116 116),Z1111,Z1111⟩,Z2342,Z3319⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,(R (R Z1358 u89 89) u94 94),Z2541,Z3696⟩,⟨⟨Z708,Z5252,Z708,Z708⟩,(R u27 Z1572 27),(R (R Z2906 u104 104) u116 116),Z4104⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z7108 u34 34) u98 98),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R u121 Z2106 121),Z3192,Z4412⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4916,(R u72 Z334 72),(R u72 Z334 72)⟩,Z1148,Z2381,Z3386⟩,⟨⟨(R Z589 u44 44),Z5114,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u27 Z1399 27),(R (R (R Z2641 u99 99) u116 116) u123 123),Z3763⟩,⟨⟨Z733,Z5601,Z733,Z733⟩,(R u30 Z1622 30),(R u57 Z2948 57),(R Z4176 u56 56)⟩,⟨⟨Z920,(R (R Z7228 u34 34) u98 98),Z920,Z920⟩,(R u35 Z2188 35),(R Z3236 u59 59),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4508,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z929,(R (R Z7279 u52 52) u116 116),Z929,Z929⟩,(R u108 Z2250 108),Z3247⟩,⟨⟨(R u72 Z382 72),Z4940,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u85 Z1175 85),Z2392,Z3433⟩,⟨⟨(R u108 Z604 108),Z5131,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u27 Z1404 27),(R u37 Z2706 37),Z3787⟩,⟨⟨Z751,Z5699,Z751,Z751⟩,(R Z1653 u94 94),(R u57 Z2954 57),Z4200⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),(R (R Z7475 u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2267 108),(R Z3290 u56 56)⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1224 u8 8) u56 56),Z2435,Z3545⟩,⟨⟨(R Z670 u69 69),Z5163,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u30 Z1502 30),Z2794,Z3862⟩,⟨⟨Z781,(R (R Z6845 u34 34) u98 98),Z781,Z781⟩,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R Z3074 u52 52) u59 59),Z4288⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4636 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7678 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z2304 101),Z3307⟩,⟨⟨Z497,Z5076,Z497,Z497⟩,Z1245,Z2471,Z3619⟩,⟨⟨(R u30 Z687 30),(R Z5189 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,(R u30 Z1519 30),Z2839,Z4052⟩,⟨⟨Z809,(R (R Z6942 u52 52) u116 116),Z809,Z809⟩,(R u101 Z1999 101),(R u121 Z3144 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4704,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),(R (R Z7849 u52 52) u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2354 u38 38),Z3352⟩,⟨⟨(R u91 Z548 91),Z5099,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1379 91),Z2574,Z3721⟩,⟨⟨(R Z720 u94 94),Z5340,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u91 Z1590 91),(R u57 Z2917 57),Z4124⟩,⟨⟨Z883,(R (R Z7135 u34 34) u98 98),Z883,Z883⟩,(R (R Z2139 u34 34) u44 44),Z3205,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R (R Z7310 u34 34) u98 98),Z933,Z933⟩,(R u108 Z2254 108),(R Z3263 u123 123)⟩,⟨⟨(R u72 Z390 72),Z4985,(R u72 Z390 72),(R u72 Z390 72)⟩,(R u85 Z1186 85),(R Z2404 u39 39),Z3443⟩,⟨⟨(R u108 Z611 108),Z5135,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1424 91),(R u101 Z2734 101),Z3811⟩,⟨⟨Z760,(R (R Z6744 u52 52) u116 116),Z760,Z760⟩,Z1657,(R u121 Z2974 121),Z4228⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4588,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z7510,Z1001,Z1001⟩,(R u108 Z2271 108),Z3295⟩,⟨⟨(R Z455 u89 89),Z5063,(R Z455 u89 89),(R Z455 u89 89)⟩,(R u72 Z1230 72),(R u40 Z2443 40),Z3568⟩,⟨⟨(R u30 Z674 30),Z5172,(R u30 Z674 30),(R u30 Z674 30)⟩,(R u30 Z1506 30),Z2801,Z3868⟩,⟨⟨Z789,Z6877,Z789,Z789⟩,(R u101 Z1892 101),(R u108 Z3097 108),Z4304⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4656,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7754 u34 34) u98 98),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2313 101),Z3311⟩,⟨⟨Z504,Z5083,Z504,Z504⟩,(R u30 Z1324 30),(R u108 Z2480 108),Z3661⟩,⟨⟨(R u30 Z691 30),Z5195,(R u30 Z691 30),(R u30 Z691 30)⟩,Z1553,Z2855,Z4068⟩,⟨⟨(R u72 Z817 72),(R (R (R (R Z6997 u34 34) u52 52) u98 98) u116 116),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z3172,Z4372⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4720 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1128 85),Z2371,Z3373⟩,⟨⟨(R u91 Z557 91),Z5106,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1388 91),(R (R Z2591 u98 98) u116 116),Z3746⟩,⟨⟨Z724,Z5360,Z724,Z724⟩,(R u91 Z1597 91),(R u121 Z2931 121),Z4144⟩,⟨⟨Z894,(R (R Z7169 u52 52) u116 116),Z894,Z894⟩,(R u108 Z2147 108),(R Z3209 u94 94),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4540 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R (R Z7359 u34 34) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2259 108),Z3268⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4997,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,(R u85 Z1190 85),Z2420,Z3469⟩,⟨⟨Z640,Z5148,Z640,Z640⟩,(R u91 Z1428 91),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨⟨Z771,(R (R Z6775 u52 52) u116 116),Z771,Z771⟩,(R u35 Z1773 35),(R u121 Z2978 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4604,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),(R (R Z7530 u34 34) u98 98),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2275 108),Z3299⟩,⟨⟨Z475,Z5067,Z475,Z475⟩,(R u72 Z1235 72),Z2451,Z3577⟩,⟨⟨Z678,Z5177,Z678,Z678⟩,(R u30 Z1511 30),Z2805,Z3881⟩,⟨⟨(R Z799 u8 8),(R (R Z6907 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1898 101),(R u57 Z3111 57),Z4320⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4672,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1108,(R (R Z7760 u34 34) u98 98),Z1108,Z1108⟩,Z2330,Z3315⟩,⟨⟨Z509,Z5087,Z509,Z509⟩,(R (R Z1354 u89 89) u94 94),(R u121 Z2516 121),Z3691⟩,⟨⟨Z702,Z5242,Z702,Z702⟩,(R u27 Z1566 27),Z2889,Z4084⟩,⟨⟨Z822,(R (R Z7049 u52 52) u116 116),Z822,Z822⟩,(R u57 Z2067 57),Z3179,Z4396⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z4905,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,Z1137,Z2378,Z3382⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,(R u27 Z1395 27),(R u35 Z2606 35),Z3757⟩,⟨⟨Z729,Z5592,Z729,Z729⟩,(R u30 Z1617 30),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4160⟩,⟨⟨Z911,(R (R Z7192 u34 34) u98 98),Z911,Z911⟩,(R Z2168 u98 98),(R Z3232 u59 59),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),(R (R Z7401 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2263 108),Z3276⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R Z5025 u56 56),(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,Z1201,Z2431,Z3483⟩,⟨⟨(R Z665 u69 69),Z5158,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),(R (R Z2777 u38 38) u56 56),Z3858⟩,⟨⟨Z775,(R (R Z6825 u52 52) u116 116),Z775,Z775⟩,Z1818,(R u121 Z2982 121),Z4272⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4620,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1036,(R (R Z7649 u34 34) u98 98),Z1036,Z1036⟩,(R u37 Z2285 37),Z3303⟩,⟨⟨Z482,Z5071,Z482,Z482⟩,Z1240,Z2464,Z3599⟩,⟨⟨(R u30 Z683 30),Z5182,(R u30 Z683 30),(R u30 Z683 30)⟩,(R u30 Z1515 30),Z2824,Z3886⟩,⟨⟨(R u72 Z805 72),Z6926,(R u72 Z805 72),(R u72 Z805 72)⟩,(R u101 Z1939 101),(R u121 Z3136 121),Z4336⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4688,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1112 30),(R (R (R (R Z7765 u34 34) u52 52) u98 98) u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2345,Z3337⟩,⟨⟨(R u27 Z518 27),Z5093,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1363 27),Z2548,Z3708⟩,⟨⟨Z710,Z5253,Z710,Z710⟩,(R u91 Z1580 91),(R (R Z2908 u104 104) u116 116),(R Z4108 u56 56)⟩,⟨⟨(R u65 Z859 65),(R (R Z7114 u52 52) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u121 Z2109 121),Z3195,Z4416⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4918,(R u72 Z336 72),(R u72 Z336 72)⟩,Z1154,Z2382,Z3388⟩,⟨⟨(R Z590 u44 44),Z5116,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u27 Z1400 27),(R (R (R Z2644 u99 99) u116 116) u123 123),Z3776⟩,⟨⟨Z737,Z5644,Z737,Z737⟩,Z1626,(R u57 Z2949 57),Z4180⟩,⟨⟨Z922,(R (R Z7234 u52 52) u116 116),Z922,Z922⟩,(R (R Z2193 u44 44) u59 59),Z3239,Z4488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18139 ok18139)
