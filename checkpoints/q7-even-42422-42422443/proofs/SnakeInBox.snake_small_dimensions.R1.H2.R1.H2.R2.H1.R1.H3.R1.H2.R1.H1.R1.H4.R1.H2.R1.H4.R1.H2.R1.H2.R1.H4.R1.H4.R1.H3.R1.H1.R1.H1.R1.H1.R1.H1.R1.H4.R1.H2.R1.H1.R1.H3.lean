import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s21292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150611973642008690728) (lf 57349) (lf 57349)) (node (lf 7315267629) (lf 8560136008302017871892) (lf 7315267629) (lf 7315267629)) (lf 16846119067) (lf 3457321)) (node (node (lf 1171595) (lf 792718200235491354) (lf 1171595) (lf 1171595)) (node (lf 1532083) (lf 103365904662576) (lf 1532083) (lf 1532083)) (lf 62129454227497) (lf 3309933)) (node (node (lf 84122707067016) (lf 639585916024897544) (lf 84122707067016) (lf 84122707067016)) (lf 68723570860061) (lf 2056439) (lf 783713205909569566)) (node (node (lf 1297071879269629980) (lf 7305577262904345001996) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 15369674949) (lf 16980598973) (lf 138550008840236))) (node (node (node (lf 1204359) (lf 1035953266137808996) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 1062930884510711828) (lf 130304812884109) (lf 130304812884109)) (lf 6913040483) (lf 3359035)) (node (node (lf 1216014783430770703) (lf 135805256138784) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 466995) (lf 127555966140476) (lf 466995) (lf 466995)) (lf 16040960235) (lf 3473785)) (node (node (lf 8043492070650799079562) (lf 6936669400828223897608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 103915996946589) (lf 7852433461) (lf 136352529055856)) (node (node (lf 15369412777) (lf 8560136003903971360780) (lf 15369412777) (lf 15369412777)) (lf 127556637982856) (lf 70927023841345) (lf 12885819456))) (node (node (node (lf 1122437) (lf 12013600776) (lf 1122437) (lf 1122437)) (node (lf 855780697969049742) (lf 130852219371546) (lf 855780697969049742) (lf 855780697969049742)) (lf 15906676963) (lf 3293511)) (node (node (lf 46731190542357) (lf 1112519962461585468) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023575) (lf 1062957272789778500) (lf 2023575) (lf 2023575)) (lf 138554371817644) (lf 11275427880)) (node (node (lf 86322065875085) (lf 7305703361494888349704) (lf 86322065875085) (lf 86322065875085)) (lf 12819325103) (lf 2023655) (lf 139648178307096)) (node (node (lf 15503581351) (lf 84671925010446) (lf 15503581351) (lf 15503581351)) (lf 5839167571) (lf 3547567) (lf 6346382606463792283672))) (node (node (node (lf 10134610055) (lf 135799082319884) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 1071964470836232224) (lf 97318524526761) (lf 97318524526761)) (lf 131407277777095) (lf 3277151)) (node (node (lf 2080579607) (lf 15838666860) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 15570305128) (lf 16711622825) (lf 16711622825)) (lf 62129856946225) (lf 16912572540)) (node (node (lf 34636831121423) (lf 8781541966586139164680) (lf 34636831121423) (lf 34636831121423)) (lf 106115557171377) (lf 17114833147) (lf 102265856147496)) (node (node (lf 15637815465) (lf 130851414065166) (lf 15637815465) (lf 15637815465)) (lf 14295802005) (lf 3293455) (lf 1116976278525575192)))) (node (node (node (node (lf 155655) (lf 1134999473396514856) (lf 155655) (lf 155655)) (node (lf 33538393350157) (lf 107762072190996) (lf 33538393350157) (lf 33538393350157)) (lf 16980336853) (lf 3309867)) (node (node (lf 147337511018500) (lf 135800021843994) (lf 147337511018500) (lf 147337511018500)) (node (lf 11363464596172608782356) (lf 11811930160) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15638257893) (lf 3260783)) (node (node (lf 1269787) (lf 8559928836122088685576) (lf 1269787) (lf 1269787)) (lf 95509714830349899516968988) (lf 2056371) (lf 107213658914856)) (node (node (lf 811043) (lf 84671790792716) (lf 811043) (lf 811043)) (lf 12027664488512300269574) (lf 16980484285) (lf 136351119769646))) (node (node (node (lf 1335443) (lf 1117019159479058534) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 96767358402586) (lf 7449485359) (lf 7449485359)) (lf 15369789603) (lf 3375425)) (node (node (lf 95667109314694) (lf 11811577904) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564857) (lf 1044938474623057980) (lf 1564857) (lf 1564857)) (lf 16846282987) (lf 3391869)) (node (node (lf 1286173) (lf 8559982879317617229832) (lf 1286173) (lf 1286173)) (lf 9298023808194401697964) (lf 16712114357) (lf 86871619387416)) (node (node (lf 1026919682631073954) (lf 882782501369053196) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1794243) (lf 70926889590897) (lf 14227996756))) (node (node (node (lf 1220741) (lf 1112518859460280328) (lf 1220741) (lf 1220741)) (node (lf 1071961176664227982) (lf 882802288551657504) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906709733) (lf 3244363)) (node (node (lf 83418980732527781374738436) (lf 107764153057348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 129755660517446) (lf 8120639541) (lf 8120639541)) (lf 69826572574823) (lf 13087703092)) (node (node (lf 12684861595) (lf 8707655911099364409352) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 13872528070710259515448) (lf 95667980976156)) (node (node (lf 26940786663433) (lf 9529720846) (lf 26940786663433) (lf 26940786663433)) (lf 14698586323) (lf 3227913) (lf 756688307798474776))) (node (node (node (lf 7305658333200028598407) (lf 9529876494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864788446912544936) (lf 108860241657888) (lf 864788446912544936) (lf 864788446912544936)) (lf 9076870068535266394278) (lf 3391845)) (node (node (lf 10268893319) (lf 16577839214) (lf 10268893319) (lf 10268893319)) (node (lf 8254890043) (lf 1062977062656868446) (lf 8254890043) (lf 8254890043)) (lf 70926084186217) (lf 711652313336627224)) (node (node (lf 105014032031887) (lf 130851011411976) (lf 105014032031887) (lf 105014032031887)) (lf 106115624272048) (lf 17114816747) (lf 11275206696)) (node (node (lf 101716705222793) (lf 8707556838504631844884) (lf 101716705222793) (lf 101716705222793)) (lf 1761367) (lf 3375385) (lf 9297933718055750565916)))) (node (node (node (node (lf 548899) (lf 1035922479812231212) (lf 548899) (lf 548899)) (node (lf 12685025453) (lf 8560181044298291658772) (lf 12685025453) (lf 12685025453)) (lf 16980287645) (lf 3309873)) (node (node (lf 85771370446980) (lf 135802974158880) (lf 85771370446980) (lf 85771370446980)) (node (lf 12685090997) (lf 11812208688) (lf 12685090997) (lf 12685090997)) (lf 16712016041) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 6493920521460625080328) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100906021045) (lf 9224480056518695862450) (lf 1035935128222482476)) (node (node (lf 12148088995) (lf 882782497342226444) (lf 12148088995) (lf 12148088995)) (lf 1035945575395639430) (lf 115457138711704186634616894) (lf 105565599039546))) (node (node (node (lf 872488965) (lf 1144052852273938544) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 8560136011600552755226) (lf 61026049777679) (lf 61026049777679)) (lf 8634112179769926238370) (lf 3195205)) (node (node (lf 1812111379) (lf 16577429564) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 8560181070686570725444) (lf 1564851) (lf 1564851)) (lf 68727060930605) (lf 3539325)) (node (node (lf 15944730714125) (lf 792708304429383688) (lf 15944730714125) (lf 15944730714125)) (lf 4362592315) (lf 16443547829) (lf 102264782405656)) (node (node (lf 1026919682631073924) (lf 127552744914956) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 1925259) (lf 3162371) (lf 136354877866086))) (node (node (node (lf 1006706695) (lf 1112497969007476748) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688745) (lf 1062946276330831904) (lf 62125695688745) (lf 62125695688745)) (lf 15906676933) (lf 3391829)) (node (node (lf 99516071190661) (lf 1112516664597741638) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639529) (lf 8707908146763358076998) (lf 8120639529) (lf 8120639529)) (lf 110621361578709332567638062) (lf 13087801408)) (node (node (lf 12684861581) (lf 846751503045066760) (lf 12684861581) (lf 12684861581)) (lf 35738221944865) (lf 136905708437688) (lf 136349911810076)) (node (node (lf 10920940896786378440712) (lf 103363622961166) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 8043744303020015894674) (lf 3244301) (lf 837753101091291160))) (node (node (node (lf 1188972293469052934) (lf 1044913185855266830) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 105564995961000) (lf 15972810784) (lf 105564995961000) (lf 105564995961000)) (lf 1908841) (lf 3424615)) (node (node (lf 14429708439) (lf 127551939608627) (lf 14429708439) (lf 14429708439)) (lf 1126004373065261234) (lf 958515) (lf 837755301926486044)) (node (node (lf 104464276209806) (lf 8707908112678497615880) (lf 104464276209806) (lf 104464276209806)) (lf 1614019) (lf 16846119099) (lf 98967589650476)) (node (node (lf 1342104577880981538) (lf 891794094777696276) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1794139) (lf 3277083) (lf 9150611967044938924060)))) (node (node (node (node (lf 1204357) (lf 9150611983537613340730) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 130851816718356) (lf 130304007577741) (lf 130304007577741)) (lf 69825364451359) (lf 3506485)) (node (node (lf 25840603750407) (lf 16576659488) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685058197) (lf 8781532987974186729532) (lf 12685058197) (lf 12685058197)) (lf 893035) (lf 3506547)) (node (node (lf 102815008792731) (lf 8707529810309797806088) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 8389566549) (lf 1135014321366990912)) (node (node (lf 15369412771) (lf 76974404141068) (lf 15369412771) (lf 15369412771)) (lf 15637995657) (lf 140204511772862) (lf 136351925076026))) (node (node (node (lf 4630618117) (lf 135805658841139) (lf 4630618117) (lf 4630618117)) (node (lf 131404458762415) (lf 108861986488346) (lf 131404458762415) (lf 131404458762415)) (lf 64328745918533) (lf 3162439)) (node (node (lf 14161240211) (lf 1112516663926652988) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 129755526299716) (lf 1564823) (lf 1564823)) (lf 139104127639781) (lf 10201686040)) (node (node (lf 33537319477269) (lf 9127067656) (lf 33537319477269) (lf 33537319477269)) (lf 12953575611) (lf 974951) (lf 126454038577176)) (node (node (lf 11745435815) (lf 1044912087954685964) (lf 11745435815) (lf 11745435815)) (lf 5302181903) (lf 3252619) (lf 138555109113976))) (node (node (node (lf 4764852231) (lf 1112516660705427468) (lf 4764852231) (lf 4764852231)) (node (lf 11216124826914795126824) (lf 1062952873400696864) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 61029942616135) (lf 3473751)) (node (node (lf 7822230220957885309074) (lf 15570231400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526441) (lf 15972810846) (lf 12953526441) (lf 12953526441)) (lf 139654017663150) (lf 1138800)) (node (node (lf 18144022454287) (lf 882780302345797640) (lf 18144022454287) (lf 18144022454287)) (lf 70922862469153) (lf 8389615675) (lf 105563719991326)) (node (node (lf 15637749927) (lf 108861181181966) (lf 15637749927) (lf 15637749927)) (lf 14295916741) (lf 3162383) (lf 1026904285441196056))) (node (node (node (lf 11342520453) (lf 16577101844) (lf 11342520453) (lf 11342520453)) (node (lf 483379) (lf 1071984262045827104) (lf 483379) (lf 483379)) (lf 66528037642343) (lf 3178861)) (node (node (lf 31338296188937) (lf 7305541231908302716936) (lf 31338296188937) (lf 31338296188937)) (lf 1548349) (lf 2056437) (lf 85771236016156)) (node (node (lf 35736342732825) (lf 1062924287440945160) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 14020102025499227619388) (lf 125355869110316)) (node (node (lf 1342130966965370914) (lf 81372450652180) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 12765696389844703002650) (lf 3211553) (lf 7084387486198430908456))))) (node (node (node (node (node (lf 155653) (lf 1035920280788975656) (lf 155653) (lf 155653)) (node (lf 4094009357) (lf 8707709960891962720276) (lf 4094009357) (lf 4094009357)) (lf 1794261) (lf 3162411)) (node (node (lf 1269899) (lf 10335182874) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 8707709976285125509168) (lf 1466531) (lf 1466531)) (lf 66527500738601) (lf 3162479)) (node (node (lf 101165338640532) (lf 6936615357632695353352) (lf 101165338640532) (lf 101165338640532)) (lf 35738221977629) (lf 2023651) (lf 837756401438113822)) (node (node (lf 1297071879269613592) (lf 81373255860236) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 14295801989) (lf 16980549869) (lf 139649520484396))) (node (node (node (lf 1335431) (lf 9150621013826612281444) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025420) (lf 10335027226) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 7181475939) (lf 3277117)) (node (node (lf 9961593105864873598982) (lf 135805658841120) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 417831) (lf 129754989428796) (lf 417831) (lf 417831)) (lf 15906726115) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 7305604282303086018568) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139100905971885) (lf 16980582645) (lf 138551552344176)) (node (node (lf 15369314437) (lf 7305793435686459179020) (lf 15369314437) (lf 15369314437)) (lf 745551) (lf 70927023808625) (lf 136352327729216))) (node (node (node (lf 10000375941) (lf 16577003528) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731410598) (lf 10335813658) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15369789637) (lf 3342663)) (node (node (lf 46732801155093) (lf 891820490371940420) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 1071964472044535876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1135037413930598572) (lf 11543863340)) (node (node (lf 103914386186389) (lf 96766150443016) (lf 103914386186389) (lf 103914386186389)) (lf 12819325087) (lf 2023639) (lf 86871887822876)) (node (node (lf 15503515783) (lf 8559982882616152113166) (lf 15503515783) (lf 15503515783)) (lf 6107603027) (lf 3383707) (lf 7084252369413516525592))) (node (node (node (lf 11208351879) (lf 78068748386318) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 107760730013728) (lf 106114751783085) (lf 106114751783085)) (lf 131407277777063) (lf 3293535)) (node (node (lf 5838675991) (lf 16577822828) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 130857722298476) (lf 16711622809) (lf 16711622809)) (lf 70926084202601) (lf 16913031292)) (node (node (lf 52229017165839) (lf 9127575560) (lf 52229017165839) (lf 52229017165839)) (lf 869299194305118384) (lf 16980599019) (lf 105564391079976)) (node (node (lf 12416524425) (lf 9530507278) (lf 12416524425) (lf 12416524425)) (lf 16443416725) (lf 3326223) (lf 1134990677303492632)))) (node (node (node (node (lf 286727) (lf 1144006672785473576) (lf 286727) (lf 286727)) (node (lf 59927477755949) (lf 8560172037099036901396) (lf 59927477755949) (lf 59927477755949)) (lf 2072789) (lf 3326251)) (node (node (lf 147337511141389) (lf 103358119960608) (lf 147337511141389) (lf 147337511141389)) (node (lf 11363716799950966136882) (lf 127555160834096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16712016103) (lf 3285391)) (node (node (lf 50031738724379) (lf 639585922467348488) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187765) (lf 1859795) (lf 1116999921246863400)) (node (node (lf 1368227) (lf 8559982881516640485388) (lf 1368227) (lf 1368227)) (lf 12027736546106338197510) (lf 1139548161054703804) (lf 102266661453876))) (node (node (node (lf 1597587) (lf 1144040757645934694) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 8707655920994969059354) (lf 61026184060943) (lf 61026184060943)) (lf 15772475619) (lf 3408193)) (node (node (lf 95668115988618) (lf 12013928496) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515687) (lf 8707908141265799938108) (lf 1515687) (lf 1515687)) (lf 1126030764565946594) (lf 3416479)) (node (node (lf 18143888236565) (lf 8707556831907562078216) (lf 18143888236565) (lf 18143888236565)) (lf 9298023808194401697948) (lf 16980549845) (lf 92369177608216)) (node (node (lf 1026915284316078212) (lf 108861046964236) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 1925315) (lf 70926889590849) (lf 15301738596))) (node (node (node (lf 13221666949) (lf 98415418540040) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 891809487940616224) (lf 1450033) (lf 1450033)) (lf 16443580645) (lf 3260747)) (node (node (lf 99516071190675) (lf 135802840416324) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 130855172161606) (lf 4362543145) (lf 4362543145)) (lf 62129856897071) (lf 12483387450)) (node (node (lf 103914386137229) (lf 8781442887394336833544) (lf 103914386137229) (lf 103914386137229)) (lf 17114325151) (lf 13872496543863466164280) (lf 105563585773596)) (node (node (lf 31339370061833) (lf 1044913185855111182) (lf 31339370061833) (lf 31339370061833)) (lf 14295916691) (lf 3326217) (lf 9150341748868272947224))) (node (node (node (lf 1122313) (lf 12013649934) (lf 1122313) (lf 1122313)) (node (lf 864788446912544936) (lf 770080) (lf 864788446912544936) (lf 864788446912544936)) (lf 9076843046387410583718) (lf 3457381)) (node (node (lf 10671546515) (lf 1466496) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 1062977063999078504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129722695729) (lf 711654512359882780)) (node (node (lf 855771350710796430) (lf 9127854088) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115490054320) (lf 17114816731) (lf 136350717116456)) (node (node (lf 128104984289417) (lf 693635715065659412) (lf 128104984289417) (lf 128104984289417)) (lf 12618104422856248672278) (lf 3162395) (lf 7084360458003596869660)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150620983040286703660) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879686285) (lf 9932881940) (lf 11879686285) (lf 11879686285)) (lf 138553096568988) (lf 3375413)) (node (node (lf 94567463469188) (lf 417824) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447573) (lf 1071953475720167472) (lf 103916265447573) (lf 103916265447573)) (lf 1117020816129425576) (lf 3359091)) (node (node (lf 10404369013426366930962) (lf 6936642379230459625480) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399599773) (lf 8389599349) (lf 107213927350316)) (node (node (lf 15369314467) (lf 9395503116) (lf 15369314467) (lf 15369314467)) (lf 1630405) (lf 140204578824383) (lf 125356808634426))) (node (node (node (lf 1409359877) (lf 135798813253640) (lf 1409359877) (lf 1409359877)) (node (lf 97318524477583) (lf 8707709964190497603610) (lf 97318524477583) (lf 97318524477583)) (lf 1876069) (lf 3227973)) (node (node (lf 10134659219) (lf 1044938474622779443) (lf 10134659219) (lf 10134659219)) (node (lf 1466535) (lf 8707755023276515573828) (lf 1466535) (lf 1466535)) (lf 13429734148749317144620) (lf 3383707)) (node (node (lf 33537051025429) (lf 846751500763136008) (lf 33537051025429) (lf 33537051025429)) (lf 4362592303) (lf 16443416757) (lf 105563317338136)) (node (node (lf 3154452519) (lf 129751768203276) (lf 3154452519) (lf 3154452519)) (lf 128657491771530) (lf 3187075) (lf 16643981424))) (node (node (node (lf 4764803079) (lf 12013633548) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 1071953475719790624) (lf 62126769446959) (lf 62126769446959)) (lf 16443547845) (lf 3473749)) (node (node (lf 117110136316053) (lf 2023518) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 1044943973791891526) (lf 12953526453) (lf 12953526453)) (lf 131407411994799) (lf 14228676692)) (node (node (lf 846763051944411276) (lf 8560136001704948105224) (lf 846763051944411276) (lf 846763051944411276)) (lf 70922862567473) (lf 1121531563521933496) (lf 139648446742556)) (node (node (lf 89464347826477860678582280) (lf 8560136005003482988558) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1744981) (lf 3260685) (lf 7822284261949826400280))) (node (node (node (lf 1188972293469052932) (lf 78073915924494) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 105564995944616) (lf 1048608) (lf 105564995944616) (lf 105564995944616)) (lf 62129454243941) (lf 3457383)) (node (node (lf 1253401) (lf 127555362357352) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 811059) (lf 864776899690758172)) (node (node (lf 104464276177038) (lf 8781695088973470040072) (lf 104464276177038) (lf 104464276177038)) (lf 1630403) (lf 2072701) (lf 102266124582956)) (node (node (lf 1342130966160048162) (lf 9932374036) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6376087635) (lf 3293467) (lf 1144001175227334686)))) (node (node (node (node (lf 1335429) (lf 9150620994035402981440) (lf 1335429) (lf 1335429)) (node (lf 12684992653) (lf 9933160468) (lf 12684992653) (lf 12684992653)) (lf 12913148743045081579550) (lf 3522869)) (node (node (lf 1215997190170861574) (lf 127550328561696) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443220149) (lf 108864268189756) (lf 16443220149) (lf 16443220149)) (lf 8255299691) (lf 3252619)) (node (node (lf 102815008776339) (lf 8781316786604770230280) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472885) (lf 8389566517) (lf 1035953271707844708)) (node (node (lf 12148121769) (lf 96766418878476) (lf 12148121769) (lf 12148121769)) (lf 1908933) (lf 140204243271870) (lf 139650460008506))) (node (node (node (lf 4630683653) (lf 806225706286743560) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 10335535130) (lf 131403519221903) (lf 131403519221903)) (lf 13134604257418583777378) (lf 3211591)) (node (node (lf 1220629) (lf 1112518862949941308) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 130855037943876) (lf 2023615) (lf 2023615)) (lf 139104127639725) (lf 10470121500)) (node (node (lf 33537319477261) (lf 1044909887320227848) (lf 33537319477261) (lf 33537319477261)) (lf 12953575599) (lf 974935) (lf 10201464856)) (node (node (lf 15503532199) (lf 1062926486464200716) (lf 15503532199) (lf 15503532199)) (lf 7449862223) (lf 3318163) (lf 139654620758136))) (node (node (node (lf 9597689991) (lf 1071955127001006092) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333678124) (lf 1071960072789655584) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 108203214782563847118798886) (lf 3440987)) (node (node (lf 7822230218758660702340) (lf 16577790056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 1048670) (lf 12953526425) (lf 12953526425)) (lf 139654017630382) (lf 1597552)) (node (node (lf 34636831121435) (lf 108860778528776) (lf 34636831121435) (lf 34636831121435)) (lf 96718788228421268288241712) (lf 8523833403) (lf 10604118046)) (node (node (lf 97318121824393) (lf 9530228750) (lf 97318121824393) (lf 97318121824393)) (lf 14295916693) (lf 3211535) (lf 9150611964845915668504))) (node (node (node (lf 11342651529) (lf 1044916484390150164) (lf 11342651529) (lf 11342651529)) (node (lf 417827) (lf 127551939608608) (lf 417827) (lf 417827)) (lf 62129454243881) (lf 3195245)) (node (node (lf 10330428900450345598996) (lf 76974940848136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723839311931) (lf 2007267) (lf 1116978478823964700)) (node (node (lf 10625612834976808796184) (lf 1071931486695702536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1459212463387459588) (lf 14020102025499227553852) (lf 126455380754476)) (node (node (lf 1417261) (lf 96766955749396) (lf 1417261) (lf 1417261)) (lf 1794259) (lf 3277089) (lf 864783494948585512))))) (node (node (node (node (node (lf 286725) (lf 9150620980841263448104) (lf 286725) (lf 286725)) (node (lf 7315365933) (lf 8781496937186935144468) (lf 7315365933) (lf 7315365933)) (lf 2072795) (lf 3195179)) (node (node (lf 1155085) (lf 10335739930) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 107763951239216) (lf 1466515) (lf 1466515)) (lf 66528037642281) (lf 3211631)) (node (node (lf 101165338640520) (lf 78074452492296) (lf 101165338640520) (lf 101165338640520)) (lf 95509714830349899919622172) (lf 2056419) (lf 1026927928699289640)) (node (node (lf 1335331) (lf 8559955859918876213260) (lf 1335331) (lf 1335331)) (lf 1026937276495052932) (lf 139104664527037) (lf 105564793733166))) (node (node (node (lf 1597575) (lf 1117018059967430756) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1044919782924877850) (lf 1433647) (lf 1433647)) (lf 15504023779) (lf 3309885)) (node (node (lf 96217938911367) (lf 16576938016) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123072213014) (lf 130854501072956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16846266603) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 84671522357256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139100905971869) (lf 16712114405) (lf 1135043458626453624)) (node (node (lf 15369412781) (lf 107761535320076) (lf 15369412781) (lf 15369412781)) (lf 876635) (lf 70927023808577) (lf 138551351017536))) (node (node (node (lf 1155205) (lf 1044933528968298504) (lf 1155205) (lf 1155205)) (node (lf 1071953480082833550) (lf 1044919784536080410) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 134706081112293) (lf 3162443)) (node (node (lf 46732801187861) (lf 13154803780) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 13288325190) (lf 4362543157) (lf 4362543157)) (lf 138554371768492) (lf 13087637548)) (node (node (lf 10537361557) (lf 792708307516522504) (lf 10537361557) (lf 10537361557)) (lf 17114325179) (lf 2039929) (lf 92369446043676)) (node (node (lf 8486285992611741450374) (lf 846754799298019342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5704933395) (lf 3178761) (lf 7084261376612771282968))) (node (node (node (lf 13355835527) (lf 135799215751182) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783081) (lf 13288128544) (lf 106114751783081) (lf 106114751783081)) (lf 131407143526599) (lf 3318163)) (node (node (lf 10268893331) (lf 15972810803) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 15838740588) (lf 1531963) (lf 1531963)) (lf 62129856913457) (lf 17046790270)) (node (node (lf 52228882915343) (lf 127552476479496) (lf 52228882915343) (lf 52228882915343)) (lf 106115624304824) (lf 16980599003) (lf 125355600674856)) (node (node (lf 15637881001) (lf 8707908115977032499214) (lf 15637881001) (lf 15637881001)) (lf 134704470204565) (lf 3195157) (lf 6862963500321660567580)))) (node (node (node (node (lf 286739) (lf 7084387488397454164012) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 882786899415564308) (lf 59926672416781) (lf 59926672416781)) (lf 1745053) (lf 3178801)) (node (node (lf 1206988891270258692) (lf 103362079457312) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 93091568025198314593337364) (lf 129754184122416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16712016101) (lf 3309935)) (node (node (lf 10404224882845128286226) (lf 5682263782215928414216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665325) (lf 1859763) (lf 837764098019508268)) (node (node (lf 1859747) (lf 693631317019148300) (lf 1859747) (lf 1859747)) (lf 12027736550504384708614) (lf 70927023726687) (lf 105565196386356))) (node (node (node (lf 1597603) (lf 1135043453861691504) (lf 1597603) (lf 1597603)) (node (lf 3154436111) (lf 7305757414586021543962) (lf 3154436111) (lf 3154436111)) (lf 15504007331) (lf 3547567)) (node (node (lf 783713206178758790) (lf 16577331248) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515671) (lf 8781695117560772362300) (lf 1515671) (lf 1515671)) (lf 1941613) (lf 3441021)) (node (node (lf 18143888236557) (lf 8781343808202534502408) (lf 18143888236557) (lf 18143888236557)) (lf 9298010295745849426076) (lf 16980549813) (lf 94568200896536)) (node (node (lf 1026919682362589316) (lf 8560181039900245147660) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 1925339) (lf 70926889525313) (lf 136354743648356))) (node (node (node (lf 1613957) (lf 135798813884424) (lf 1613957) (lf 1613957)) (node (lf 26941189365801) (lf 11811553312) (lf 26941189365801) (lf 26941189365801)) (lf 15638241477) (lf 3293515)) (node (node (lf 99516339626131) (lf 13288128563) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 13288603718) (lf 4362543129) (lf 4362543129)) (lf 110621361578709332567834702) (lf 13087752250)) (node (node (lf 10537312397) (lf 7305757404690416893960) (lf 10537312397) (lf 10537312397)) (lf 1581121) (lf 136905708437736) (lf 116558702215196)) (node (node (lf 57727649128457) (lf 1062927584633028622) (lf 57727649128457) (lf 57727649128457)) (lf 14698602707) (lf 3178765) (lf 774702706307989528))) (node (node (node (lf 1188963496369373188) (lf 9530433550) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318457409704) (lf 15570108448) (lf 97318457409704) (lf 97318457409704)) (lf 9076870068535266164902) (lf 3359079)) (node (node (lf 14429642899) (lf 2023552) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 1071984263253835880) (lf 138001394393243) (lf 138001394393243)) (lf 70926084186161) (lf 878294296783290396)) (node (node (lf 87421510402190) (lf 1062924286098653192) (lf 87421510402190) (lf 87421510402190)) (lf 565315) (lf 17114816699) (lf 138549740404776)) (node (node (lf 8560118009301034123400) (lf 846758097832902676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 135254360342678) (lf 3195163) (lf 837755300114546716)))) (node (node (node (node (lf 1106053) (lf 1026916380069101614) (lf 1106053) (lf 1106053)) (node (lf 15906250925) (lf 127553281785876) (lf 15906250925) (lf 15906250925)) (lf 69825364451415) (lf 3391797)) (node (node (lf 94568470126730) (lf 1466400) (lf 94568470126730) (lf 94568470126730)) (node (lf 134702859493557) (lf 107764756545596) (lf 134702859493557) (lf 134702859493557)) (lf 1925227) (lf 3391859)) (node (node (lf 10404369013426501148690) (lf 81372987424776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021037) (lf 8121131093) (lf 107215269527616)) (node (node (lf 12148121763) (lf 1044912086343483404) (lf 12148121763) (lf 12148121763)) (lf 1908935) (lf 140204511772910) (lf 126456320278586))) (node (node (node (lf 4630585349) (lf 135802974158899) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 8781496940485470027802) (lf 131403519221927) (lf 131403519221927)) (lf 59930162520133) (lf 3293509)) (node (node (lf 10403094675) (lf 1044938479656304700) (lf 10403094675) (lf 10403094675)) (node (lf 1466519) (lf 13154107460) (lf 1466519) (lf 1466519)) (lf 13429788193594314407980) (lf 3408255)) (node (node (lf 33537051025421) (lf 882780298318970888) (lf 33537051025421) (lf 33537051025421)) (lf 8523341883) (lf 991351) (lf 116558433779736)) (node (node (lf 6912548903) (lf 130851279847436) (lf 6912548903) (lf 6912548903)) (lf 6375989319) (lf 3219847) (lf 16912449648))) (node (node (node (lf 1543626759) (lf 16577036300) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446953) (lf 12616957984) (lf 62126769446953) (lf 62126769446953)) (lf 9003074085041039229124) (lf 3490133)) (node (node (lf 6641530511650192507012) (lf 15570108467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 15570108510) (lf 12416622745) (lf 12416622745)) (lf 139654017663206) (lf 15301959780)) (node (node (lf 1302559) (lf 8781496930589865377800) (lf 1302559) (lf 1302559)) (lf 70922862567457) (lf 136905708339384) (lf 92369580261406)) (node (node (lf 11879653543) (lf 107761669537806) (lf 11879653543) (lf 11879653543)) (lf 46734814781461) (lf 3293453) (lf 864774698855563288))) (node (node (node (lf 10268778631) (lf 9932529684) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 127550328913952) (lf 1466419) (lf 1466419)) (lf 66527500755045) (lf 3539303)) (node (node (lf 18143619768329) (lf 135805256335464) (lf 18143619768329) (lf 18143619768329)) (lf 1126003273486450842) (lf 111830139851395718072385586) (lf 954870333855924252)) (node (node (lf 35736342749213) (lf 1044909888931430408) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 70926889492541) (lf 105564659515436)) (node (node (lf 1342130966965370924) (lf 1044916484389994516) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 8255168603) (lf 3490077) (lf 8486276985408123666472)))) (node (node (node (node (lf 1597573) (lf 1116998268758130752) (lf 1597573) (lf 1597573)) (node (lf 15906349229) (lf 1044916484390502420) (lf 15906349229) (lf 15906349229)) (lf 12913288357382577569822) (lf 3359031)) (node (node (lf 1216014782356905990) (lf 127555362160672) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16443154581) (lf 8560181066288524214332) (lf 16443154581) (lf 16443154581)) (lf 909419) (lf 3408249)) (node (node (lf 120409073901723) (lf 666607520231620616) (lf 120409073901723) (lf 120409073901723)) (lf 106115557073053) (lf 7852564565) (lf 1117018065000661092)) (node (node (lf 11611218053) (lf 8707655913298387664908) (lf 11611218053) (lf 11611218053)) (lf 1613961) (lf 70927023841401) (lf 125357211287616))) (node (node (node (lf 9463472261) (lf 1112492471180820488) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 127553684439066) (lf 131403384938639) (lf 131403384938639)) (lf 130307766132963) (lf 3227975)) (node (node (lf 46730922074131) (lf 1071960072789655603) (lf 46730922074131) (lf 46730922074131)) (node (lf 1368215) (lf 13154385988) (lf 1368215) (lf 1368215)) (lf 138554371817700) (lf 13087506460)) (node (node (lf 33537050976269) (lf 1062924286098145288) (lf 33537050976269) (lf 33537050976269)) (lf 12953575583) (lf 2040055) (lf 136349643374616)) (node (node (lf 11745419427) (lf 1071933685718958092) (lf 11745419427) (lf 11745419427)) (lf 6375989263) (lf 3326211) (lf 139654889193596))) (node (node (node (lf 10134560903) (lf 1112519959240359948) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333678120) (lf 891820483057057824) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 108203214755541699262988326) (lf 3162463)) (node (node (lf 7822230220957683957892) (lf 15838576691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 129757942218856) (lf 16711688377) (lf 16711688377)) (lf 62129856946281) (lf 16644137080)) (node (node (lf 52229017165851) (lf 891787499318853640) (lf 52229017165851) (lf 52229017165851)) (lf 96718788228421268019740704) (lf 8255266875) (lf 94569274638376)) (node (node (lf 12416589993) (lf 127552879132686) (lf 12416589993) (lf 12416589993)) (lf 117112149942421) (lf 3244303) (lf 1035911484695953432))) (node (node (node (lf 756688309476966532) (lf 1044916485397217300) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 417811) (lf 1071986461069115424) (lf 417811) (lf 417811)) (lf 66527500754985) (lf 3244397)) (node (node (lf 84122774184073) (lf 630578723212591112) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860085) (lf 2007251) (lf 1134992877333479452)) (node (node (lf 1297054836638056472) (lf 78074720927756) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1459221259480481796) (lf 16980599021) (lf 11543642156)) (node (node (lf 4094042157) (lf 8707655917696434176020) (lf 4094042157) (lf 4094042157)) (lf 2056411) (lf 3375401) (lf 8486529186987256873000))))) (node (node (node (node (node (lf 548869) (lf 1116985074618597416) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 7305793440084505690132) (lf 7315234829) (lf 7315234829)) (lf 1794205) (lf 3244331)) (node (node (lf 147336437276676) (lf 16577151002) (lf 147336437276676) (lf 147336437276676)) (node (lf 1482805) (lf 108863462883376) (lf 1482805) (lf 1482805)) (lf 13282160193960349040680) (lf 3244399)) (node (node (lf 101165338624136) (lf 639585920185647112) (lf 101165338624136) (lf 101165338624136)) (lf 95509714816837451367415836) (lf 2056403) (lf 1035935127954047016)) (node (node (lf 319523) (lf 666609719254876172) (lf 319523) (lf 319523)) (lf 1630279) (lf 16980549821) (lf 11677859886))) (node (node (node (lf 1335435) (lf 9298276031209849946212) (lf 1335435) (lf 1335435)) (node (lf 3288719375) (lf 1062934181702795290) (lf 3288719375) (lf 3288719375)) (lf 15772459235) (lf 3350935)) (node (node (lf 86871016292486) (lf 891809487940640816) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515699) (lf 12617515068) (lf 1515699) (lf 1515699)) (lf 16040943843) (lf 3375485)) (node (node (lf 8043618172539877081226) (lf 693629115714191368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139100905906333) (lf 16712114389) (lf 85772107743256)) (node (node (lf 810742502202294404) (lf 8781532961585907662860) (lf 810742502202294404) (lf 810742502202294404)) (lf 1486246157188972610) (lf 70927023743041) (lf 139650862661696))) (node (node (node (lf 13221601413) (lf 1112516660436992008) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176731410574) (lf 1062934183045595162) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 130307766132933) (lf 3195211)) (node (node (lf 83417800140907063963435012) (lf 16577495108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 127556637229126) (lf 3825639449) (lf 3825639449)) (lf 1957999) (lf 11678081070)) (node (node (lf 10537361549) (lf 8560081958509419560968) (lf 10537361549) (lf 10537361549)) (lf 12819226783) (lf 113643749955258445950943288) (lf 94568469331996)) (node (node (lf 1384489) (lf 882783596853854222) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 3211529) (lf 8486258962213521129496))) (node (node (node (lf 13355901063) (lf 846754799298174990) (lf 13355901063) (lf 13355901063)) (node (lf 106114751766697) (lf 1044943972181000224) (lf 106114751766697) (lf 106114751766697)) (lf 9076870068535266394310) (lf 3514795)) (node (node (lf 10671562903) (lf 15973376110) (lf 10671562903) (lf 10671562903)) (node (lf 4094124059) (lf 15972958318) (lf 4094124059) (lf 4094124059)) (lf 70926084202545) (lf 17047249022)) (node (node (lf 87421577519247) (lf 129751499767816) (lf 87421577519247) (lf 87421577519247)) (lf 106115624304816) (lf 16980598971) (lf 126455112319016)) (node (node (lf 15637749897) (lf 84672327663636) (lf 15637749897) (lf 15637749897)) (lf 1098995421161226388) (lf 3227925) (lf 774704905331245084)))) (node (node (node (node (lf 548883) (lf 837764096207568940) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 108861583835156) (lf 59927477723149) (lf 59927477723149)) (lf 2072733) (lf 3211569)) (node (node (lf 774704907278172292) (lf 108856349188128) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363716797751741530132) (lf 130853695766576) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 136904835899561) (lf 3342703)) (node (node (lf 10404368998033204142098) (lf 666607513789169672) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665309) (lf 1728691) (lf 878307491996762156)) (node (node (lf 11611218083) (lf 792710503452639244) (lf 11611218083) (lf 11611218083)) (lf 15503777927) (lf 115457138711704186634747966) (lf 12080513076))) (node (node (node (lf 7158066364012550996100) (lf 1144050653250650224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 103364428267546) (lf 7449468943) (lf 7449468943)) (lf 15772442787) (lf 3178821)) (node (node (lf 1204243) (lf 12616958003) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 108864805060676) (lf 2023609) (lf 2023609)) (lf 68727060930661) (lf 3473789)) (node (node (lf 33537319477275) (lf 693629117995892744) (lf 33537319477275) (lf 33537319477275)) (lf 9298023808193998979228) (lf 16443547861) (lf 98966247473176)) (node (node (lf 1026919682631024772) (lf 9396011020) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 1794187) (lf 70926621089857) (lf 15435956326))) (node (node (node (lf 1105927) (lf 882803942651101196) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 96763331870752) (lf 35737416622121) (lf 35737416622121)) (lf 16443613413) (lf 3342667)) (node (node (lf 99516339658901) (lf 13288529990) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 1071965570348073030) (lf 3825541145) (lf 3825541145)) (lf 110620845065368920025317422) (lf 12886040640)) (node (node (lf 12684861589) (lf 103363220307976) (lf 12684861589) (lf 12684861589)) (lf 35738356162593) (lf 1121531563521933496) (lf 10469900316)) (node (node (lf 10920940896786848227366) (lf 96766553096206) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14430134419) (lf 3195149) (lf 7084360455804573614104))) (node (node (node (lf 1188972292462395396) (lf 16577052686) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105564995961004) (lf 15838576672) (lf 105564995961004) (lf 105564995961004)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 10671546503) (lf 127550328913971) (lf 10671546503) (lf 10671546503)) (node (lf 855787295844221082) (lf 1071986462277091436) (lf 855787295844221082) (lf 855787295844221082)) (lf 70926084153393) (lf 878297595318222876)) (node (node (lf 104464276209814) (lf 1071931485487611912) (lf 104464276209814) (lf 104464276209814)) (lf 581699) (lf 16846250171) (lf 139649252048936)) (node (node (lf 3959808045) (lf 882786895388737556) (lf 3959808045) (lf 3959808045)) (lf 135254360244374) (lf 3244315) (lf 7822284264148849655836)))) (node (node (node (node (lf 1138821) (lf 7822284277342989189172) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 129752305074196) (lf 130304812916909) (lf 130304812916909)) (lf 52232909938719) (lf 3424565)) (node (node (lf 1171471) (lf 2023456) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 8560172059089269456956) (lf 12416622741) (lf 12416622741)) (lf 7449976939) (lf 3424627)) (node (node (lf 87421711769747) (lf 666607517949919240) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 8121131061) (lf 1116999922857476160)) (node (node (lf 15369347235) (lf 1071933684510359564) (lf 15369347235) (lf 15369347235)) (lf 1630345) (lf 1148555360443678910) (lf 12483166266))) (node (node (node (lf 1409392645) (lf 135805256138803) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155279) (lf 107762474844186) (lf 105015240155279) (lf 105015240155279)) (lf 59930430971973) (lf 3342661)) (node (node (lf 14161191059) (lf 1044938475629772860) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 127556503011396) (lf 1564839) (lf 1564839)) (lf 13429788191944845590572) (lf 3441023)) (node (node (lf 18143888187405) (lf 891787497707929608) (lf 18143888187405) (lf 18143888187405)) (lf 4228243487) (lf 1040503) (lf 125354526933016)) (node (node (lf 6912598055) (lf 9396289548) (lf 6912598055) (lf 6912598055)) (lf 7449731143) (lf 3227907) (lf 17046683760))) (node (node (node (lf 2617368583) (lf 1044933529236733964) (lf 2617368583) (lf 2617368583)) (node (lf 11215908654132681343016) (lf 1044938474622779424) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1892455) (lf 3408215)) (node (node (lf 7822122132367603810436) (lf 15570722920) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622837) (lf 15838576734) (lf 16711622837) (lf 16711622837)) (lf 131407344877742) (lf 15436636262)) (node (node (lf 18144022454295) (lf 107761266884616) (lf 18144022454295) (lf 18144022454295)) (lf 35737953509409) (lf 8523849851) (lf 95668115193886)) (node (node (lf 11342766217) (lf 882783600880680974) (lf 11342766217) (lf 11342766217)) (lf 1531287650685304852) (lf 3326221) (lf 8486529178191163850776))) (node (node (node (lf 10268778629) (lf 12013699092) (lf 10268778629) (lf 10268778629)) (node (lf 434227) (lf 1062977062656868384) (lf 434227) (lf 434227)) (lf 57731273498665) (lf 3309929)) (node (node (lf 18143619751945) (lf 135805658988654) (lf 18143619751945) (lf 18143619751945)) (lf 1126004372998078618) (lf 2023669) (lf 1035935127148740636)) (node (node (lf 35736342749209) (lf 8781713103371979554824) (lf 35736342749209) (lf 35736342749209)) (lf 1859779) (lf 14020102025499227619436) (lf 116559775957036)) (node (node (lf 1342130966965354530) (lf 1062930883167911956) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6376087579) (lf 3178785) (lf 783718701655769128)))) (node (node (node (node (lf 1138823) (lf 9298276011418640646208) (lf 1138823) (lf 1138823)) (node (lf 15906218125) (lf 8781695095570539806740) (lf 15906218125) (lf 15906218125)) (lf 12913288357382309134366) (lf 3522871)) (node (node (lf 1216014783430647814) (lf 127551335628832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 12617236540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1007723) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 6493947543058389352456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139101174472877) (lf 7852564533) (lf 1117019164512288870)) (node (node (lf 15369347241) (lf 103363488743436) (lf 15369347241) (lf 15369347241)) (lf 1908873) (lf 70927023841393) (lf 126456722931776))) (node (node (node (lf 10000343173) (lf 882803942382665736) (lf 10000343173) (lf 10000343173)) (node (lf 131404458745999) (lf 129752707727386) (lf 131404458745999) (lf 131404458745999)) (lf 15638241507) (lf 3260743)) (node (node (lf 29139004497941) (lf 1071960077420576828) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023591) (lf 1044942874280263748) (lf 2023591) (lf 2023591)) (lf 130307833233580) (lf 10604339230)) (node (node (lf 10478020867438799962132) (lf 74775380885512) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 17114341567) (lf 2089207) (lf 138548666662936)) (node (node (lf 15503515811) (lf 81373390077966) (lf 15503515811) (lf 15503515811)) (lf 7449731087) (lf 3350935) (lf 5829873772398985314328))) (node (node (node (lf 11208302727) (lf 98415686975500) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333661736) (lf 13153894432) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 131407277777123) (lf 3211615)) (node (node (lf 7822230220957885309060) (lf 15839158380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 130857453863016) (lf 12416524441) (lf 12416524441)) (lf 70926084202605) (lf 16644595832)) (node (node (lf 18144022421519) (lf 8560181037701221892104) (lf 18144022421519) (lf 18144022421519)) (lf 106115691421873) (lf 8255135803) (lf 95668786282536)) (node (node (lf 11879653513) (lf 129751902421006) (lf 11879653513) (lf 11879653513)) (lf 16443416773) (lf 3260687) (lf 9150620972045170425880))) (node (node (node (lf 1155211) (lf 98416625713178) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 129750962896928) (lf 1482931) (lf 1482931)) (lf 66528037642341) (lf 3260781)) (node (node (lf 101715094446217) (lf 5682236760618164142088) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860077) (lf 2007219) (lf 774706006654812190)) (node (node (lf 10625612834976808796184) (lf 639588121490604044) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11953940565910645915652) (lf 139105067180221) (lf 136350985551916)) (node (node (lf 3288702989) (lf 103364025614356) (lf 3288702989) (lf 3288702989)) (lf 1794203) (lf 3408169) (lf 1026913081534218280))))))
set_option maxRecDepth 524288 in
private def p21292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a44350482f8a960a2c0b8c6150d3905b60b682b902e120b62e786a50bf119ce19c82ee8cb3196434886728d2714f429482d70a9d170e2e1869309e91876212846a8c2b1aac30a45998ada16622f4c5c30c3a0a9207dc0fb054a2c5c2f445098a120b0a336c66d0d6617f22cbc207093212d2123c5610b2d091612282b7048d07160c581c48c730ffc09046298502159c17a45538a7a149431c436b85020bba1aec53d0aa50cce199835d054a2c5c31441078a8206fc21684688203041c156810086cf0dac15483668aa70b842938552903b207441685a1105d2d16297845496870cfc2cc4b3f85be07b2588c045032519de16d81048b7716ec33b409380fe087c02280928cfb19f4319c69b0c652c3e021814d01212c0e29e8af8960301fc023809295f30b842aa4815837611b231cc2e10aa5182606983e68c0b0b8c2aa45bf810202a22dcc1c1084a11a22dac5250a9916ce04482590a57173c352860e832f13ac0ce419380fe024a05ec52b15ca2be405e8ae7092e064c4b585b3157a065c5668395102a2b8431984dd0b7219f40ce4197817a2b9c1db852b15ca16cc55e836d032e125c57c8185005a009c011818d031616fc0f986090b7619341d383f10b6a278c05480a7068e090c5a189b7076612ac2b186050c071a8c301460586da1734317837b07a6023409484128b6b06142958ae515f202f457384970b7e07cc30285b50bb60edc0c9896b00a6027a2dfc0bd16222b9a2d9c19312d614ac57280bd15ce125c1c9839b159a2b841b78053076e137422c838b0c7a16e43438b11099d065e0c9896b017a2b9c0008007006200d44db8abd07260e6c5668ae116060edc22c860b071616fc32141938a562b9405e8ae7092e2be41cf8397073a2b845668abd09ba11641b783b7086e067433c867d0b6616e431c8633071600041be40bd8a562b9457c81850932064c11281f30c06181c2d985b90b8a1734306862f0cf216dc0cb896b102a2b341b78053161e2a4459f8ae107362af401a837b00260f4c029852b15ca2be4014801b00da022407980bd136e286c580819501b52cfe4b5852b15ca2be427581cd04b12c3e2958ae50932061457c8193044a07cc30185b30c5e19e40cb896b102a2b3402986050b6a176c11d89e30772027a40ac52b15ca0e4c1ca8abd15c21fde1b68437006a0df20cbc52b15ca2be41cf8397073a2b845668abd06de10dc0ce837d09d600e45488b43136d064e2958ae509322be40c280270046064c548819712d60e7c1ce8ae1157a13ac0ce88150cf1065e0cb87f700622c044db48158b6620523fbc1931522065c2958ae515f22c044db80890b9a16cc587419783262a44014801b032a065c1ca839b073e2b3455e896b06de014c58785b30fed2c3e2958ae509322be40c28027004620563018b0f03e51fde01a85c50c5e0dec1e9806d01e6036c3bcca1b01ee29ca0cec4370965065e2958ae503262a4457084eb032e009c011819d12d60e740548779157906762958ae503262a4457084eb004e00b40148023033a073458787f68ef310dc4f182271029064e2958ae509322be40c2802d0052009c01188ed168626dc59f82a9168a09b40f081930ef12d160ce821104e22a9c19c833f067a29cc26c813b075a022c09385cd148616cc173860303ed2d0e013801b1683084c0494b3f8a562b9457c88ed167e07840c9818f03ba1de657085550efe1de423f877c967f14ac5728023004e02a44f1849915f20614014801b04e209b40ca8211154e0d9416d8a7300fa04ec4b5808b00a200c42e685cf0b6616d430185c703ee01b417380f71486286c0a280d496770564597c05907720272587c227161d14ae47588ed165e0e4c1cd8b3f15ce2cec0c684a1168200b400d846b08a213541c284bd0ad614ac1e48510968306fc0de84d6967f2cbc1c98acd076e0e744b5805306de0e6c5708459071618ec2da8605030a00b400d849d162207cc0fd8451070a102c2624b03893a06145818b1103e52cf62dd8608967700b40138b3989420eca59ac37d163b2c743194b2f957a00b40138b35042a2cbc2608b37880a0eca597cabd030a2cbc4db8039092a2cd42508ae716222cdc553821503160db4013802311d623b42c48adb098a0eec219819306fa09b4139862f06760d842d98249058619140538167074e0fdc5214b37840607cc30185b30b9a023409d8a72966b2cbc4db8039030a00b40138a9103fe2cd40cb80890b9a16cc3018b2315ce12841d9840509792cd659789b7152207fc01c8089165e26dc0ff803906da06142e685d10b6616e4301863316460df45738b3388662cc625084be965f009c00d821f01252cb6352860496570164594c22b013d2c9e04f8afb95f61812592c05300dd2c8e24e822903e52c862918550963f0b6c1b44b1d8b7217440444b1b8d4618e258cc4e109652c5e359861c962b180c35185cc9627016404f4b11804e008c112822f161f02a44f14b0d80720222585c34b161315845794b078b9a2c1635185d8960707ec580c0270036024a57fc6a30bd52bf62f68afb8d4a176a57cc1fb004e006c1038093136d2bde34086650ba92bd61e083ea95e714fc2cc48298a8206ec16141a38326068c0174807838211ba402c80710521204402480788e611dc403406780ce0e42578c42108b506760c7819d005d) (ReplayFast.packedGroup 6 0xefc5f64c038be20e9a600cb1b0c5d2ffe0c5824897fb112425f4bfb963617125fcc00b0135084e0228213011d2fde59e81f285e715c41794bf581d603bc0174bf3960a02725f8c2270022176c04f4011965a12641138647002207ca593c227164e2bd202ec05d00f92fbe023809097db0144594443f831a10fa5f5c48100dd2fa6032822501590f761ee851097cf012c1c24be58886114c2884be38d1a133a5f0c45907152f7e1c584cf17bb1a343204bdb8082077c03e4bd9816a04825ebc031010d2f4e02583e107092e9e11d85be97270fdc34c4b7980a2027222fc20d170d10fe21f845f08612d8e028809e968301940564b35816a035a57ac4990adb089c0fa43458ada0d141784af184562c4a417c16516d21aae004809c8d53125c11584d083b7076c0f482c28d4b019405346a380a21734582809e8d3f027c00581f28bfb00c42fe469b80722cd234cc03716c51a5e1b68ba68d2b145c41746918a722de2304c5330c111a0e03f8b408ccf14e4578445d8a72117222dc53908b50dee1b6837a86ff0db41bf437d86da0df21f5c53b07d5152629d8af48a6b14d42a445478a6a151a2a5c5350a95164629b85908b1f14dc2c7438d86de0e321c5c36f07150a2613b8288851709dc145428f84ee0a3a1c4c36f0711192e1408b928c4f1a7c32540138c4e004a305c6270c15178e31385e28c8f1a9432346558cce19522fac6670be919ae348866a8cd31aac34a46658d561aa232ec6ab0cd1189633286248b6f1a6c2db463d8d3618f22dec6a30b7916c635185b08cb71a8c341464d8d46197227ac69909e9192e34b84f487f3196c1fc43a78c960e9a324c649074d191e32383a68c8b19341d345bd8c8a0e9a009c5bd002516de2db80128b6316c40094b4386da10dc01a867c96270ee458941bb8a8206ea076c3cf01d9091e29f82468c3b150430e4b0f8a7e2d0a31cc0830c71181629e86048b6b14f42da45b98a8216e240ac5411029048e0418122823f020c08f412581060492093c083024d0e461b98390815b0204056406786e6019a2cac53f0b290bde14082f685eb0a0417a4121810604821e8c37507a1025603f8094811f01fc047454f8a7a153a2a6c53d0a99166e29f859a853f09fc14f446b8a8211aa403c541100d11be2a0846e88cf150423344698a8211a2236c54108d910c61bb8430870b0dc41c240a78102029a048c07f01210fb62a183ec87df150c1f7455386e22f4a247c48f0aa51a2e03f8b0e8d131a24330c68b0cc12d8e09880b116c602325eac6310b8d2f4e02683df08a60e1230fc3fd0c3d2f4611982c28d1b19943464b778932081c5bb4bcf8b1a13425e6c23b09ad017602e805f058517f65c2806d059e17f2336c66d039d19f61be85cb8cfa12ca11ec6270b9506c60298b84835306c400d81a881530204031823d015118b60b382c28c3f0fec28845f3967a17ca152c2a50c5a187a2f6c6a50bd92f2e01480da9793088c0d84bc7839a01c25e2c5c70b9f1a942e74bc386ea0eca5e0c03117512efe1ac8aa6977b15ac5794bbb80620734044852b04bd2ee602d803f00f92ede19e8bb702e50bce140834305e519fe03f867e976f0ab41b14bb58a222e741bb83b2976717ec0bd4bb186a2096a5d7c019005206aa5d6c3c70a212eae0f180ff00f92ea60e68b248d2b1a5427a4ba7807210dc59a45e587a6104a039c0c90b8e1a942f2407180e600040384ba581ce19da2f3c69b0bcd268e01b803b134517ae2f586a30c5d2e8e0dc824285e30a041784ba182f617ac35185f6973f0ecc5cec4a9094e1442055c08101552e6e0e381ac973306b414b82c2972f03dc01980b1018d2e5607980d69727159c1784b9186ee14425c7c6030cf12d9e1d18b668cff0114048462380b616fa182c67f060a1a2c31145d78c4e175a5c6c135011517ee34585fa8d6f183c12d46718ce21a7c35b4b8b810602d431c4b898102016c0534b87806202225c2c03100dd2e0e0968b7b01622d8a2f8c68b0be12e065be808896ff0a14141802e96fb2bdc25a45b3806207342d946118cca18425afc03916bd2dee01b8137010d2de60da8af096ef00dc0468af709651a06332868096eb0b7c08240ed81da0fb22ccc53f068a16625b9c3150ace162a177c281061a0a7c1778049032a2dc605a802e96df09fc06782d5053d1c0604182810e0108b6116833296db01b42ecc5d90d4617125b5cb4b0db9193e32783a68e030d0c17745518a7a154237fc6ff0e012be629e8af88e07174403785c98d3617222aac53d0aa91bfe37f81ef0e0519ee352867a964314f459042eb84f20baa5b4c3f702ca043a5b3c0b1021d2d962ed86318d4a18c25b1c10f16c32bfc2e64b5f96be021a57cc49115f12d7e1bd8b5d8bae189c31b4b5b8c7a1a6c2ee41778d7e05dc35c46178d3e185a359c0c305191886359862096a31aec5a886be96b3020c1888628837706ec2354b57834212fa5aac17105192d1e19e8368905f14d4164882e962f0d2426b45fd839e0a9458b85fc8c370d145a345c18b82186a146c27705192d4e29f85610b292d460ba86ce8ca31aac32846f38de616bc37c4b4f82c61afa5a6c27f06360b4c296829e83a70b4429a81d296971b842d586ce8c031a443004b49810602040b64b4781060a042b682f68ce7020c140867283a7074c2a586a18c02)) (q (ReplayFast.packedGroup 6 0x30a624c8cba8c8b07fc04445f180b22c1458d8c29013d0e9e24c820505ce0e9c32285f1167a044c0068cf69a7b04ec046466780720dea0dbc1b70ccd34ee029838a9a7308340444d3781e20fb269ac44909890f4605c83d096c32d840434d3386c207741394d31859214d2697c58d099934b609e813714b12f2e09a882e902f011c1c247eb80a601b200dc0290036036a3e9c049179606ba350c1cf0a971a842a547c387820f5a30ac7eb0c2a030405f88168c2b18543e147cf86e60eca30ac7cf018a1f4a2adc12d19e50a3e14786150d3a156a695c2db06c934a615c82a9020931ae00a8c6a9a4f05c41474cfd8092036c01481ac996f00fc65b807c8fdf0ee467e47eb8f861fac06187ee9a4b05945bc4d238b12161c22a4d21829e036268fc34b0b35347602683849a37085466a4b6d80a233840374aab840e080c55540e581d2039401747ab80a22db404f47658eca12143d5482f95fe2c141de882e9a3310dc1be4ca3887a187a47cc05100b223e2622c03918891ad6075802e8b1f155c2c785790cca1ad2199c24f03660cca051c0590772028a3f4c4af0fd11ac628b8ca28b8317043584b1d80722c741bd4d17875a34562a0853f09a9344e028806e9a23012406a469b86da1a6a687c25b19962c4a5b4cafd16d13436244861c97c7012406c80d704fe2f8a685c5cd01112fce0288bf30b99342610684e109691aae355810e9a0f01641c54d05868e090a5fcc201044e096c307860d165a2c145fc8cac98c704ac6314d03825a08340454219807a0862680c49d09be081c268808d19ff175c3474b7d96fa023267ec059071133ee0b38c92849b00c40288b63013a2e14036833701c209340d985fc99f307fc0f84cf7893207da67ac053071133ce01c808699e3071c5c24cef8b36165415484f90aa115962b08b0e8ac7158c2b283b299db08a40fa455b8a2e152a175c55b05d533ae03285be8b1f155c2c74ce9864a2dba66ac4a1098132fe0b283f7197e027232bc5d10b9e18cc32b837c8b770dbc66a448788b2121c2dd864099cb0f446174683808a1a0a0dbc187036e07ca0c4c189030e339232bc0530b8e18ec036806f07160b3c32b4ce7894212f264dcc9b17b133960e785ff8bfe10ea32ec3ad097d17fe32e85fe9887010c0a6808e87cb00cc62143dd87ca0f72671c3ff024933865f985c482172cb42e78499040e191c0458089021600140fb4cdf8a7a124a617c4c5097e158c6174cdd83c2085413945b78b6e174266dc50b0955336625284a307be0f642884cd782b2027266ac66d092e1922669c05317c300c45f04c5588a23152668c0df1739333e57b8088999b00dc0444ccb960a1832664c3bd02c60282663c2d5020519f61b6843709d619f2662cb05165d330e59e85e10135330625084d8997f178c3274cbd806a0ee45bc8b6506f92f8e05982c28cbf2f8c322441b8cbe106a65dc4eb168532361008c8c997308f40374cb78042036a65ac63106f9329e2f68b2d194e043a659c4990b79192631e8648972b00d41bd806d07a62e52658c4990c8d32be11580a0995b126410081f2995712640f94ca9824a314c0904ca7801a07ca594c3bf165132960a3809099470b242a34ca1845e2c4a63ccc790c71327e24e81f881930324004806c8027004c31b837c993b02c460b4c9b8686049210cc2190325326602980330cda2fec6214c978d1a1782631c03300a2310c2e385c50bda2c146314c9588f612ca226c44d0359324e02d8bd103b603fc5dc4c9181e20fba58cc4971631323e2e78b7a991b12640cb4c8b87ee0eec2de4c7f80b631fc6404bd1814e2f442df4c8985aa0a7a643cb5d0119321601480af035a0a1c0634c8387b630c2640c05b17b531fe05385bf01fe03f45e8c34717a131f60a28c7b816a049263cc16918ef0ecc092856f05e131d62e385cf17ad31ce309828a98e30574637c3f7170531b6154816e982f05741fb810e97c304dc60b8c428cdb0edc5f0462d82d218b232ac0b50cda2f6227ac65509e9315610a81a88cdb04940b48c548caf06d4336869087d70f041f583d70ca2195a635c023035931a61b98b3898cf05f42fd85de966b051459a4c5f877a317a632c1010e4d318e0ac8b6796ce0272630c0b10191317e0b1809c98bb01641dc8159025a316e04e8b07010d31661ac877498af160c1f1841298ab192c2094c538686192a628c4511829313e2288bd2989b081c34b4c4b85aa0412624c05100d9311e01c8437188b2d740434c4381ee01b2620c38b16b6027261fc03d012130f610f80949877086404a42d78a520b5a61cc3bd02ca028261bc0d50a66035a61ac08916bb2d741be4c338bb6173c0444c31894a30be2518510985b02c40988b689857069c0d5844f053d30a61c5822508ae135a613c5d70c9d309630f8511094a0eca60fc0810942112460f4c2388660df232fc6470cbd30861b883b298270ef460942d785ae154206fc0b707a1036606f801901b1307e21f8bc2897312e41d94c1d8cde197421d4bc3897a160c2be861f1786144260dc049035600a406b4c198682192a60bcbc5010d30562508215097d304e0b2809c980f17345828c068d3f17542e68b3d160a1a7a608cc07181f176c2e7808a981b17340464c0b809a11441c24c09884a11a2603c227162530161df822f16c50f1e1e383ec97db) (q (ReplayFast.packedGroup 6 0x128468d8b311a2a160c2be84410c3e31a404182f504061c3267cc03904f209ec101849d011232e658a81f6911f00e413c827b04ee080c04485d5167a18940f8822f11ca346c447857302760c1a64ec8af00720db413e827b00b216c42e6820301110e660f58041089206a460a81ab031606341cc846f19130b5c2494c79811223942ea849d167a09e413d820303ed044e07381728133026409a88ae81330db413e827904f616dc67985d50b9a2cf457f810d022602641d281f896af00e45ab8b150c8931d61ac825a98c316244424c1989c2133a5f9c155024d2f5e2b784aa973f08bc0fc4b918942087425f4b8b816a01245ca45b784fa09ec01c85b719e52c5e58b84d48c5701043154b59809235125abc27904f6089c67c4b4b86da2d7a595c0f7018d290e0a28b8a910b0ffc0a484129107128426b47e980b20ee46b08b2a8fcf032c017470187a62c7237ec05118bd1a9e3f487e68b87170c35385788df7083434b46f986ea2e42361c1cd0d861fda379c14707fe01fc0488019003a31e2378c12b19391bae10f84c28dcb03dc0958c608dc3149c2a646dd8536171236cc37107b2100c5cf46cb80622f045e28d3885e7135c26d834b09522bca08ec11d05e51b1e1de809c8d8732e431b46c1892e137425946bb80b62e9a145c315183105c614581710d611ae605a811e8ab312040e745338ab215e2069c53301a63222310c0cf1ad5184e31086128a8f144c24285468d3b146c146428b8a2e0a2a339c2dd1641199628b8d308c57077c0d5461b8a461532301c3490b3516462ab85908af70d0426c432597e62f5a116c08113c229c40418a4102b22d2435f419b8c062bfc0fa81f1074a0034089417783360be403f808302ee2624040822d12f9066e0cd832500fe05dc4cf83210d8514d629a85790963199434e43258d7601fc0bb861b1306020c3398988833705dc03f857b0c36260c0418989136e0b5c2588b4d064a19cc0cd44b185ae05dc03f89b70c5626cc2bd861b1306020c4c48b6b063212c4339c12b132513461df84d089631be425886fc8c5715ec0fd83b11ad115ee03f808102ee25f4041857b1311186e03f817701062624040897d053215ee116899e8a6f04d409e89e686b7104c21983d306fd0cce15e8248866300c40288c7500dd0c3e0ff820315010b362198c4485370ee42f8419b8de61bea0bbc8830dd60204166886910da0a6c4e8820305ce1b0c365819b02ee1b0214dc6f10d761bac35c82f906421b0c10381ff05350b3637886bb11061bac00b801f059a1b0c190819b00fa08b44a78031011a17344178a9e82ef1ae416780830c3619cc5ac870106d60d0437286cf0dc205dc35f86c70b420384199422d8dd60b9c365861b0ce62d6438086e50d9e1b840bb8537112608b2166c20303fe081c37886bb0dd61ae414d8a810406081c37586b90de21aec0ff829b154607ec1d88bfd15420ec45fe84c10db212fc166852d03420b4c2a786c1090a1b72166c3b116ae09ca14dc291064a0c64187829b0dc21b3c3658559059a0cc46b3835b0c5619942bd48838de2020c4418203145e0a6c1488a430aa21aec36e832506322d2a441c083110a220c04089c10de21bac35d86c3064228bc6b986cf045a103c370422d8d720b3404182fb0d96186c380836b06821b940bb86bf0d8e16840708227045935ce378808b0ba617ec1a680810106270451181811adf058c51d46f1810635cc6bb8d79062e35bc09686f10d8535be0418d751ade35ca6bcc0831aea35cc37586b90d9e05e46b74d779aea28bc0968a549aeb04d409d8a229ae7020c5a7cb4f025a04c44f94b4f93ce1bfe09b8a228de3080c37f46eb96921bc4067807f01022d3c6ba8d7312fa0564375812f0532267a6b9cd75169e1bc40678081025a35ca6bacb4f0de201fc4c98d75026a35ba6bacb4f0de2033c0408d729adf0a6452a4b4f810601fc4c48a230de2033c5a78a2f02761aea5a7c2990de11bfe14c8a2e8de31bfc37882d50206039c5a78d751ade27cc09886ba9aeb1bc437f82d50206039c5a78081137e04c46b9cd6d0dd535c610b84c09adf04b40ac86ea969f020c4f38a23026e1aea37fc2d5010602046b586ff1382040c51180e7169e28ea6b5c08300fe054a37fc321061e0c6419282d5020604046b580e70dfd35b66b689c902ba276a6b6c16502b229aa37fc081073e1a4c5b58a7313c6056437f4d6b8102040c08082b9057a35aa378c2d5010601fc040898312fa262437881030202264c15c82bd01ce04ac0ac86eb06320c3c19086ff1ad7090403d82728de301fc041898913060b5414f899f09f20b9c09982f502a61bc26b4c5890981359e2a88b6a9acb081c0464c1183fe30426b1c25f0a56022a6b0cb5b0cd9357e57c860500f9357618e83669ab70284665825a9ab30a646884d5780820a440f181a69aab051c04745878b0e14426a8cbed04563542692c3bd1a49354e1138d411aa3332c12c4d4f808a086c0c94d4d81ee0d440c14ced893a33b2268c4d1013d352e02c866c99c30eac017415f847633aa02ac05502be0272347cce100d913462f0868d09a1182e1db8d3a88cf182c3474425884a119a6a4c03d03252fee0298b2517f619b26a3c147187d351614c81a69a87075c0c581a69a83089c04f4d2f893a34ba69fc44f088214425b6c16316d9) (ReplayFast.packedGroup 6 0x20e614c88388cab05141ff8654917b051445e4d458016013c6a24d89811a10cc5ae4d459a8a16fa6c3c135025a29626c2c1c7050e06a20cec49709ba06726c1c0391a3136061da82a09aff07345fd4b61825a2d8460b418386b2060a6bec377031a00ba6bdc27f01b531d62768c748937126c1fa85bc9af307042364d7787fe049a60bc12d182d35ce16982c29ae310cc34d4d6b99d6070441a4d67801632aa6b0c2e719d9197e24b865e99630fdc65847e585ce1f9212dc4e104b52e860ae8ba10de135161128caa9a87125c1db85bc9a7b1e843db88e5867e166a32cc06d00de03cc0e38cfc8a93126410288e4836f152432c81b69a6315bc17a4d2f82ba0fdc20e4d07825e3416173827a99f30d4412d4ce98452218a047c045011d0c161a9830487830f0427a87c299bf125c25a4c7b805a06b212dc22903fa096a60ec0dd005206ba0a0c14118f5116e2108c1d08b519a6334866f0d212e3e2758b8e980703fc6014cdd864206b265fc50b08a932e60c28caa90672cb4655421b84fe0a0c0d6408f8436023a0a5c4591065023e0a5808e995b09fc14184ff0a1a11540d64c9f807e03f405980d698fb0adc0b74bab87c614420a1c143024918b63168baa98070a5c6884bb184162ec208dcb1b0cd903ae075811a971f10dc24c8201171e00142e54be9892e172a5d5c39902dd2e3e6468b8f1959218e0fe88628c5b010402d8bab0c5920ce24e8832916701040f188b2979f096c0aa8be891e300a40d348ef85323482472c57509690c1610584ed0aea0c1425a418186b2060245ec3ff0825118e09c8182838b118c0e248b3852e069a439c1fd025e0b9c67685f304f521c61fb8c030de1219e33d860e874f04bc1d3486386a204bc173825b0336183241cc0b502863442091c3ff024520de14c8102906b1a946828cea906708a4267411b8686046c0b7482b86b2097a414c13b03011f4e1ff8c7c8f2b0d540c0479380b601941d0426f846e02ac19e826e8f1706a45a682728ee7077414b81a88bff201c1ca84688ab309d409280b9186113ce1d684c089e3018c5e841eb8a82150c0f4c0650721076e10b860680f301e4675823704661a941b9805b010200fc1cc8bb916fe03fc64983290a820e4203cc07903d207ac675823704661a941b986bb00b602045bf83290722150408381da86ff0edc67a42a187ee16f2148c2990fa606a407981c700e1031e07b83e50012031a140c5d10b92173458d83b5036211dc69d427d80a619b20d1c1dd034509ee1fb815d022109de13f8281065909d614282810249026607580e71a21004e04c84330072004c13a88a8813309dc04c8495097d09e605a814300920a6406e427584ea0df213bc013115109d631b85d70c89099601c8644813309e413d803903fe32e432240138132004c43441a3852206a2009c01304ea068c150808106fe09e413b803904fa10cc278822519d609b413781c703aa06840ee84f30f160ce413282c300c202b2278c27904f600e445e837d0c6a2cf464f427d802609d40d182a1098a12fc251827d04da09bc05581dd067a0d9213ec279046608dc234864b0f2e1dcc3c9879508e6080c45941a3847612845e68ba709b209b413780ab01de0d2c16c8828802700e43038433034609f413d836d014e013c00941a38c0e09d427882a101020dfc01c81a319d609b413781c705b20d7c279826584ea09dc0ea81a105861b2407785fe8347181c219827509e20a84040837f06f208cc11b85b9014a311409481a304e60d842ac41a384f209dc0d082650d921e2c19781a30afe046c17b45ff81d6068a2acc32907220e82279c833106e20e45fd883489e308ec2508bcd174e09b413780ab01de0b641af88288653150c07882c286370ca408c832e8547150466f42a1863611c412582a1054613c42798279095a11240f084c504da08dc32587970ec21e4c2ff85588637112466e81e1098a0c6c0d441f9967a07e23cdc3bb179d1ad622c84e30b1a20aa0edc05b0102076c03c86b4873303f45dc437f81320dfc3cd886703be0e64438826d04e60cec43188e504ee21cc1b284e305a61e3a431c099182a10cc431813b18891e6e1bf827900b61aec2df8b89073e08941198237072e347c45e846d11de23c432587970f3613243ca48f18982131425285b505e21e643cb84790f2923be45988f111de080c2c68782962b138c2c687b6917b09e413d8039117a080c0448b1503e10dfe2c4827904f613042628495075a10cc1bf81f9044a077c1364c9d81ce040a63cc299035130a61de8cbe964f08045934011840200425b6c3bd16d92f5e1dd8d2e8d5313843544399842a0e620b8c2c902e1151e2d48546973f00c469e4b8d840230a25abc20f17192bd610a8bfc915f080457a469584ee1a52217c42f17ad229e19e8d2a911f01046a143358772341a175c33505d51a4623b86908b97172c1be45eb8a5a33a221fc4a7087d03b62a180ec8bcb17ac1be40998132087404c858904f209ec44784330982335424a83ad0bca2392447c0990c0f162426245e5973e0dfe01c8607167a18cc2ea837f19e604a42f248818b1235c23dec27904f612740fb470d8f761e9c2d587bc81332d5c3868c9d111e22bc04c80391102020c1ff820318d231e2447cb57114d1abe30086ae8e1b0854457827504f232744478cf911ca)))) (q (q (ReplayFast.packedGroup 6 0x26c108820700720784139826d04760c6421f808d0ba218cc1be84330f160c240d4443f90d2033401c8137060e246c48e843317d10c660f082071ae1026e066809b12c906de58984cb066901561dc8059066a1fbc650805518be06da185c04904220a640a78c1c8137081c43481e1019a00e404d89050d36022421985d50b9a2cf45828aff060e0c2c4a7887b06321184117869b086600e404485cd16362c142ea8b3d05460e544b48925087e0ffc312895b07722cbc19a85f102aa115c2548127092600640148285017206b429485108c4b0b941a28cf709b6002c22b8c5f066a2572230c039011217345828780863308943c0430b819a078434d8433007202242e68b05042206a43c0822504d62d34184c3190d4d0c1e094813b025a04dc486891304220c2a04dc1e1019a00e4414808d0baa17342e88b3d0c4a2c1457f8b1b0c660df41bd843307a631e443683090136118411783070fa621ec1ca892300b2317c493487b82b236ca183c04905ca0d1467b800b030a317c0d68287060e15cc45e82f512de15bc26c4461893207d40cd869f05ca0ef43e989268137026c117895508c2136c1a283950fa6253462e892088c3115c230833512990c26024890306121f4c47f8d05120d0c2648182e519ee06140d682870612242a436c1e118f2089404d886d16260e5424c81f503360b943e9892290db12640fa819b05ca1f4c47f409b920612640fa8cab05ca002c3e9809b02b22482414c1e1019a04ec0968d7110522482434c0cd127120a63e98a430686192c38088bc8f030e544828b1312b5033662680cc8caf018c138833d09e9182e151886c8a4f2c842a885270825029611b823303c20a8c040804909ea029c052840d028a05bc05980e71afa33f44038c8889eb012410d802300c22e62052c1e10092086c63c82370546020405284f517a205bc14b83ff016a31ec63b44f58092078415680b3013235f414c82d7100e0d9424981a504e512be52187d318a622f2066c24b0072081c34d8b1d011210e421a85d50b9a174459e85c9095e182c06686571a8a01b45368be101ea21f443d8a1109ea364450e4657807202242ea8b3d19d608945368cab0016195a066c60b095e00e410380890ba617ec2e885c90baa189459e8b1d07a61a6c219824b1b7a1e040668d45170a196443481c7050e226c6c88aa902760c24576823b015609c40aa834d1051226e1438a9d02760c2456948698072022458e869b087210d42e685d10b9202ec066878100da03d456388d911aa13d2066c039011217442e48b1d07a61a6c21985d5167a33ac1128d6719d608dc1198373009202040328b7f174e1a940f5806d0cb203cc14b8be317a20ca40668067020e00ba3c0c039011217442e48b1d07a61a6c2198dbd009202ec2e68aff0baa2cf421a84390496227c44d8a570f02299c4348d9114e921a601c805300da2c6c27a80e306fd1e06040837300ca1a946758155044a36d46558a25030a2dc232bcbe11429182e10384af14da00e404485cd160a27740288c5f15a912be103869b08660784151865710d20e5425782110f02182c6c5823b01522e9c0558271002a008c030833d10db2ebc0d6460b807202242e885c90b9a1a6c21a8439163a21b458d803900a6182c1bf806d17c214e4071887509e921b65078a9b1b4e2b323c0c0390112092c53989f314aa29945358da71b2112be219877d0f1612bc3c048698cae081c34d843303c20a8c01c80890ba2172458e83d3049601246de83950f8621a45658d9115b121a601c80890baa1a044348a9b1b422b32434c039011217442e485cd1636014c305806d08ae03cc6ce47c3847602a45d380ab04e200840308ba5067a2ebc06d4657840e1f0c01c80890b9a2c14125839510d221b40288be1180a195c507486d937e334c4ec4869872a1f0c01c80890b9a2c14125886900a2317c6028657158921a605d8039011217442e485cd163a1a6c21a843910d22764436805300da03d427a8d9113b51f0e01c8089072a1734582824b13922994602865689eb2c6c1b683b71a860dfc6db83c30f86126c27a4baf84fe35ca185c3ff03c206a45d78125061609ca624c03918f20a645ac843300520df4688863701e608f46244dbd84220a42063c0f7018d36ee34b8a6c9b0b012414c8c7916b200a40c68b4501b9031e0388d85018d36e617685109b6f2c6c1f5837e9b2300e46c84d719ae231e20e2c063038936d609a8db385ce33dc006810c9b6316740b843098aea0d5418445cb892e10dc26e85ca9b4315d46d041a38422068a6d7c43318f11a8616886a0999f333c25944d18b1a13426d6c231010d36ae423884505851a3e028868e9b5314fc26d424d8b8e176c12646578072195a6d3c4df092e368a6d2c2d70359368e2ba813d16f9368626f8cde97d3137c5f446578772195a6cfcb87178a31226cec69b163a10cc1e98c8919f931e61088c78986b10cc61a4d9b840e2e1a118c3bf00a217342e88b050b92027404f823100d9333e01c8cce9b33125c26e8b429b2f081c5864d958c6e175c6c74d93877e32e6117869f8d3e02224a8c0890baa173459e8b0519710a8624c819b0542254265ccd67013d17f665c81ac8463038419b82310bf936461da865683370b9c09a819b1819363e10380889b1b04b40ae81809b1728645388cd31595) (q (ReplayFast.packedGroup 6 0x31143178b05014204dc53640a193ea04ec5008a1d0b120ef40b18cd5014208bc50f443b83f6076c59884c50876080c52b8aa7155a04dc5548b53081e16343a9444b9662062456f443b84062802063c215018d10a618d89dc882f0c6c32a43f9857a0aac081431b8636004c10a81e108921e2c69a42a385560a8a1a1c203154d0c6e1cf831a866f015419840fb81f6015409b8a6e8663080c551431b80aa259c009824d060f014402a80fb17c229ba07dc055142d038e060837a8027004c01c8c3501c603ec0098ae1042a13143be8b310b062d4c2a687830b461dfa166c7cf0741038e1cf80e28463131425f8b3104e609b42518673100e124a071c0fb0462004c0718395007202242e6895b160a2c6c5898335044a115c4418ca112d1038e07d8231002602ec1ca80391b3e2c745c385cd0ba218cc10a803906fa10cc28e80e285470aa412440e396362c141b684bf1662125415183b90fde2cbc2de80e3082e0faa151cc0515950386167805116c602740d980e0846303ec0098039139202242e685d115fe18cc1be843303b608c44e88d75138234144ed42318fa6290c1a181db05e2192c25284bc83a70eb420940fb80aa03ec1cf8adc8313127415140fb802609340e980bb00aa00e41b6824b1b3e2e1c02885d50b9a174458e8b3d0b9218cc689837d059e14740c485b1078a0f5c16781890ca619ac300843b039e108c0d981f281c3038419b80fa83a701544b34013840607ec01c823103a60b3418389d30026254c18d8c45010e10cc2e68b31160a2ab41cb8ca115390c6e18d8059072e2a72009c8b703f6004c01c824b00a20c6c6228433166236b4556431b807204b451887d314860d0c2f8843315520df45b28c5e860f0b340fd804903c2112469a8af50ee630540d584a303162c841ca846f09250b360e9852885230ef434741d383f6074c01f829103be0a640fa8b591a6609b4139888f00460d7c03e824901fa128468a833e8523074c0fd8379073e077c6c28c7902520b320e9c23100720db419883f90522074c5af8c45010e0f4c21985d10b9236f44b241d383f600e4094812d05320c6c31b823d03a60c1c494431b86fa10cc0ed429187f20cc411881fb00720db4484831b16be311404383d3086617442e48290863707ec18d43f9866208c402a803912e227941fc81c716da2ba21fcc4c303f604a4624433183c213dc11881fb00aa0934024829903ea2d6463c8029085210cc2258c45025204b462480dd125621241ed8db90fa5093602a89de84630cc4118839f14ad08c6198823103c22a82118c33103f6015401c824b1266271452c888b111a09340948c45010e10cc1188b3114b5093602a833114b22714446888b14ae07ec01c84491662296c1df822f0f560934079863107f10cc619881df007e0e7c0fd889d114209b4139835f06c2017407e82c3037a2d62198c6250cae04a449d83311395195e3128657139618940fd80390cba071c49d8d130b8e17143188b0506fa10cc5988c0514f119760fd8c491275195e312865580aa2b72312c1e109ee189402a865502520cc449e46558c4a07840fd8055189224f2313c65d19c9189602a89cd03c213da305c4490c0d17c632584c48abf0c4406e452980aa2a8a27bc44918f1130e6d78c44866331141988433038e31e218dc299025a270c183c839148616245d2831a83a700e462481c71a25026e2c484c280ab00e404d81d3040e015435d8623171208dc27b8307086e172c1be86370bae023409b812d0276281451a88bf118233ea183c4f700aa026c31182251712081c01c8529060e04ec04685d50ba22cf4319837d086601040ef8c8101ce040c16a85fc860f0c1c0e98aa08a5313dc02a809b0c4608dc1198b89040e0c1c0e98039007e14a409d808d0ba218cc1be843303be086c46d862c8a5322e445a8c7e80ab081c34b809b072e14a4103830703a600e42af813b011a17542e685d1167a2c1458d863306fa0dec2f88ac7093201522f8c30713b9157e01c89d3153a1264044869b163a17542e68b3d160a2c6c02a4529860e29b227bc207060e36ea265c26d04e60cec695446197e605ea21fc2d70aa214940d6433f85860334138833f09b10fe61be837b08660f4c60d40cd846a03321e1c2851af50c660a48125062a22120e9c207013601ac125804103be084418386970d3610cc21c81ab0352062c0c683970eba11ac3bd8693036a074c3bf4309842200e41bc8d8518f204a46c44307873e026a151c0391b25029602081df03ea31e45ac8c7f0852029211cc2c1055e040a0fac27f0506069a066c2390585026e626809a8133026408240a589ee115204dc0cd12ca0c241038869019a00e405281f5011a1744319837d0866026a0fac1370276244a04dc0cd10d2026c1ca80a50612081c183895b0546089411d81f512d10a8e0f080ab0b7e09c400a802300c60a86030833d0c1507d601c808d0ba218cc1bd836d0b9a350c1e185d5167a1ef41db837d086a10e458d849903ea32ac150855f00160e2429d862707f21054680896a814b0c24066809b040e21a41ca804903c200e418c808d0ba218cc1be837b08660f4c15187c3014a02ac32b85be863304b409d89210e021952137c04904e609bc6958365052e069c00d8029081a0352184c0cd06122592185c37d06f610cc1e9830a8613) (ReplayFast.packedGroup 6 0x4b445c48bb9a5210a245cc82f0b9a156a1e5cc2d15fa349211fc4590fb902b611f80ac87930f2c1e48124916f122460446b18a2e2d54358462585560af40824465840611920ecc2fd0c4907160ec81c4916b0dbc6c0489f842234ca2ffc1c10bfd1aa61df86a8831b11040c6489d816a326a13ac13704e9226e10a8d348a8f0b442a3488d81e20f1a445c08318ed032601980c891070064642464984022fc2320c49d0c9209f2266c27d08b21334320487f8b9218cc5f5837c8c0715a41d945fd9a3e180c0554465840e07fc5414431887a17f20c6c18d08ca10c243ec4d5162e2ef2436c4971a1121a61df8cae90bb2ecc2ef485b8062081c6cf4857840e32e2428c03b0b9520c612a875c903f352c5ee881d89ba116424b83b7099d1e2e66e81aa8e1b0d1c121459f8e1a167c40e88310f15167e2d185a70b3e207a418c5af0b4a16ac418450f856a143c1f646bb844e1aec6a04849991e176a419c4d3038210aa0a1c4010285157e2af888490530b946764815841a089c4a84813960a2ca2408c4e11ab51fd62708bb08fdb00c4046442d837e10b4235455f829e02d42af87d28f8701e400947bd9a560d9c19d826c8cd314e4210866881d3039c07480a68f1716743d24431894610c23afc8330bb51b1e1038188868f16fc1a380a6889b014436342538ed21d8c129875e821701340f0844c800f173c6c7800702151e062f6810e8ee7001459141718b5e05c23b3c1ff03111c3e23c84850ecd09a612482688d77332c12b46a780a2350234dc3510da11a1e1a8870e8d0b03dc39541af99962ec2023c047043e06ba335c0f70e5119761f083c284ef053c13b465984060622141ccc50b9906be141827f08a206ba137c21504dd195e1738730889b0a0c13f844c84df077c1374275825204c413a887e8cab03dc43b42778b1209da329c23b110518b60a482748c4b146c299427587fe09d2311c0d705aa0372305cc2f0b061312300c2110c1517f62228c2484d709ac15582b706c917ce0968924828702d41768142801f04b41fb8b610776021c0078c268be30fb42ddc50719b510ae21584688b6317346c7411b8b960674000811b0cf1161e2228ca28b0320542128107035510ee21d86408a53173458d827c8463078422482308a1315cc44244f782ba2e4a266c68d17ad0e6605a81428467014c10cc3b70b75073e600827c81ff0b440e740a5884e12aa03cc39d01fe0e7410c839d014a01e434189a4813730c404d40a5873a029404281df0082320403c862317120e5c1cf8225046608dc07388c314ba2ac431682c3140e13dc16a89a3026e2acc6b284dd040e2ddc2ea8433167a17f2052c39d03be01e41cc8623171208941198237118a297c3168a0909ee00dc09b8ab91aca081c052439980f20e7c55b421980f2231a07fc0790d762aea052c49d0baa173459e8b1b03e6002c33640798432077c01f8079014a0de41cf8683195a215410c805b17720e6407f8bd084331a0c35d82190d06188c112839f00f202941cb89b3092e13344c28981086e13741db8459099e1a1434386310c7a0df4000866c899b029403c839f03be2e246408c9d13660b6c01d89b10b9607ec139410d8be60432184c2e70fd9086605289b480f3077c31184f7046e01e40fd8219014a0e641378855192509be02081f483f30e9420e407983be188c11986bb09ee01e41cf846d043202945dc839901fe09bc10c839903f200fc03c821503ea31fc29e885108b2204c3fa8485102109be02d885710b22f420fcc623046e1aec42e885b192507564d0812f1329068e65a85f8814b0de41cf8623046e08cc5c48055034607ec0ea803f03f2077c05281f5099a18b20fcc1d5034607ec3118237044a2e2401c8c8103be039c137816f061622045ac87d30c6a12540c282e503f107560d181fb171232040ef81d483470e7c311823704662e2428481a31902077c07380ff06120cdc17887d302dd068e2848379073e2e240aa8623046e1aec640804103be03cc073810305aa14a410881a31aae06345a28d23110a05ba294c22500aa00e4183808d0baa17442e98b3d0c6617ec1be843314de2a8c0d6818503e612740bf835515dd14263118225007213dc0ef821504de22041858b59092a18d40c28bf689ef2e2464081df042a075607381d504e5133610188ba898704b409b89e8889703c41c8443b8d1a1332214c0e702dd105e2c08586866f1404284424d89f612aa0eac2db020502660098099049a0cdc0ea4111821a044400683a503ed0cde01c80890ba218cc1be85cd163601540ef839715920cd423984770ed10756126809900260cdc02a81d4866f01544b3803901121744319837d0866172458e83d300a2344c5f58659090611c434987b28663361c519813b144d0c6e02883e483bb030458e40fb8642036a04cc09903ba093407d8039010e1734582805514de01541cb8ac900b2317c56b43079a5a27dc09d8a0283bb026402a824d03ab0c1c4b340a183ba07541614099802611c402a809903be0284622843318f20cda050c37903f604a40508330813309340fd801308e20cdc14c805500720de40a7830b1b0a18dc0e381dd0bae08f46898087127a04b44958a43013220e2050c1df1b09004e21484170636004c01c80a101121744319837d0866085422540a1807207ec21d843306fa))) (q (ReplayFast.packedGroup 6 0x295437e8a9e87172744037818915290336341899e80df01bc1ce894e80df1a0c4cf803100de17346c78aa30b8a0e4c1cd8a9b03622a840e380cc80df01bc5528b1b07362a8413e839315350626341899f03121b1c0fd84cf15450a0613e86430bc63012037cc5115460e744a7839b15420e4c54d82070932014c0188a9f076a2e1c2e785d50502171c31d868100de32541c544cf898e133c2bb894e899f025c2678aa10736004c54a44cf980a177431e827d1536066c1c98a94833730142f0868d0bba00c4028849d045e0efc0cd887f099d15de04b839f072e01040ef827304da2a8454d833b003e092415581bd1855007e00f8a5501fa025c1ce8a950072317451781e7828a0ffc521889d02e5007e52a85b9154a025c01f839d152a00e40f3857718ba01f404c8a2f003e009425083ff076516e602c8097007e0e7433687e9152a18ec540803903ce18c404c807d06fa008c10a84330c55079e2dc81e7154116e60ef857795021fa437d8aa51546128418785048a9f34940b283f70162152e3c085da8a6b052467140b7816e14d22a2c86503d6224229ac049029e0a641ed80dc8543111415084c08a630eb462b8c828a0b00e4282451589ca07346a84511868e05ba070c05101c1119e2338b228a0b0a6c68544f180a2344c2ec8b28899b039408144cb89422202258c3df0db1033610a8c55009a114434980cc890708ec675865288ef014c36e806e88d307fc3b98644854315fc2884231842a08c20e2c23b038a07845d380ab04e2005401182a0889b1d143a782550e950f0e2898534876315a45a984c085a330f42288c0b19b2104437541ef818e042c46240c783de0ec443b821304ea33cc2e885e70b920b4401c88ab188a10cc42080c711290b4616888de8763012410982a7056a09fc14283b1020a03521d8c213054e0ad4206810507850e3e24e83b70c9d0cfe27184cc85a322ac34182d086032c1437e42d191560154429426f892e0efc3274213873e042c455826f03be010465641ef83de22aa085c39d1156084c08588d6853b2c1c226421b825a05643a1421389fe0a9c238854f1082143415982b5072611ac0268105112a197432a873d0e7611e439c41ef8d06214a0cdc035180a176c2ee86310b92066c1be41d586de0edc32041d38d462e1a0e1c243015506ce0188d7e835700e42e5408980620654044419b88ee344a0cacbc50361064621982b305620a9c15a8dab086e20fc0bbc04d0435054e0f787b2823f16743b7411d83a635a200bc01705aa20da083c3b119c103fe15f84f081a72a041008aa281a32a8c0fe899c802f005c1b340cf8406066a065c33d02dd01d655f87c31371009e4eb801312fd005e0a98cc701960344067811f002e092c06982d502ee009c0cc81a103aa1bb437a80ff0a2a070c35081b50ded009e0bb81530a8a331c06880cf042601d408f80170496047406982d5032a009c0c88107067606ca083c1ab175e041c44387e5116106460f0807b032220043f3419582ee032c068824b05aa099c131819501fe0756013802e81ff1bbc37680ff0de9054e663829d05aa1544067811f0ea1041e0d58baf10aa080c45840cf80ea033c341815280eb047416a8cc70196033c35c810700e9047e663811f023a1f4a08fc1290426075400b811e8357062c0d541d583c21ef409480d303aa104c1d4817705aa009c08181950fcd07560948213169a04a400b811d05aa041445386b9073e047a0d9c7450e9a1d243a880ff836603fc16885150a9506961df849710ad05ae2588576823f047c0ea898a823f047c518813b1449047e09a812d14ad041e03c8104802f11c43498016819b11c414f81ab1662041a03ac33d023d009e03a8104802f05ac013826d002e06943b280cc82d7033401381c302d612140f7c47d0f5d05ae3878768819b009c0b581c3019a0a7a0e1c33b0a8207045d740cd82d6009c23882d504fe03343b587b3037f11ec3d840cd8a8203342dc416b823a1e640e181bf03de1dfa08fc11f02d507be0f78788837f009c00b847105aa09fc0ca81a5042a1b5438e87f1053e20942a08301037e1f9c1c7846b08da129c19f4301802e047440c8b4d104e0c0455184e9154d070e00b8b6f0a621eb200bc017004f077c6254017802e10cc265819504c60a7c2a08027198e1f9c0df8075071e2ebc034833d0155009e21984830c95005e21980d3002e009c1d786210356085414f81c3169a104a0e1c5410c420ec41d7847101a60b5413f829d082634ac2c582b70a0a0cfc234411f82e6047a0dfc1bf0385120e241847f0e11192e385872109021c7214fc7fd100a20943ff88228387070c3f3411d86721b0c14f864b023a034c20946c392262dba14fc29f06721b0c5ec836a8d870ea4361429f85aa0ce414f891389f20bc23f3c0d10fcd242e58186e1196d0a460b1829092132c1c62f4907807230cc62f4903806a2d745c34653894202a411d86531a1a02ac26c8b0b097923fe2a685b50a4612f2434c16310d115a62b4859491870e4c4ad48c181022ce2410ca51187a263a1f7c6a5014e01841f7481f9ada288c6b789c0900708bc40f480186e60dc41d047ff88f620023fec7fd10421ffc23a88029043120c23e88208ffb121423c847f0ff922fe03581048d870dac17880b50802222a070c0350d8501b6070806c9173) (q (ReplayFast.packedGroup 6 0x16da11ac033165507661dd849a805b04ac5d04027875a156200ec025004e007457c81d880570594511401d8da200941a6802b005a007416b8261091a08d2130c6f71001091e29685670622162a11ac49103590766016801d05ba10fa0e7cccb04b9065629f85610df100ae01587230e4216ac38a4027804e1b6a03ac5a70dcd00ae01587190b521c5a015c5af0b5a1c92013c6df0b521b8a012c3ab06e209840128ac103b22bd41b88743004a26a4015895914c6098456088cb11921ce401383ab06ee0dd41b98abf00ea2a9c25f84c11a7e158410184250e26065423d871080eb07641b88261004a2b0446588c90e3900961308ae5004a0eac0138bfc804b00ac3a1802511fa00d44dc82611376218442f83730e72009c1d58375097e13042198d3f0ac213640e789bc804b00941308027075608d453d88f311ea2bac2bf8074846b00ac0128a9100721ce401383ab046a12fc260843306fa18dc2eb823d161a2ea436e884d1096133a11ac02b004a2a44130873912f207060e681ff011100961b98261004e0eac1bb8025046a2bac00984c10b7e0d1c24186db048e201c0e0423586e609841bb8025046a02642df80a70db62e9c4038aef1a3e1b5a11ac7390496031c11a831900a600e401383ab097e10cc1be862f163619b4387831286330984015884d12f20c4e38e834284c30dc455e874500aa0982162c20b154d09863a28a91041a08d601386c48057009c3a281d900561bd20ecca910e8a009c0ff86c4837707fc0dd41b7877207ca06bc2e7022101d636e8a91004e2a9c1b386868057009400e807907560dc40168375013213040ef8bdb04e6069c3048017169a17ac64f40278e8626dc01383a9005601d406b83d30631035e0fd8b1d0de901d60ec82350dea009c0fd8b1d07a6035c4978075073e2a4452286fb043a291a06bc1d90e7206dc0fd86f5161a17442e48039004e00740158cd30fd627ac07980d683b307ec37a8b0d0ba218cc0ec83d30ccd07660db812d046a07ec37a8b0d0ba617ec01382f9004a029c35e86d302aa0c9c190831d06261b8c36486d10d9a146416281d902fa1ab430b86b2846b0dcc56686f5004e08d410b8098846b2a444f181fb0dea06ee6038b0c836f0dcc53481fb0dea2c342e88633036e29fc6c18a7b004e172401c83a9005a007458e837d07a610cc1cf893f0362071c3c581ad0646104a0dbc21d004d01d601382170dea01e402a8978804f0dc455e86db0d3601d41bb802706e6201c13081bb0e8a009400980a71a3e06dc0e0c6d715d906de3a2869b00ea07ec01c8aa7036e04ec04685d10c660df42198377004e0dcc4038261005a00746d28492836f1a6c3a28055042a29fa03ac69b0db61d0c1b881b7073e070403a81df037506de01285bf004e1d1436d8739154e07ec1b8823514c625644eb8ac3173e17345828b1b036d08d63a2869b002611c440041bb88e20ddc1b887050e0e1204242871b0d8e1c7a013c6db0d36009c3a6870b046a0eac26b837706e606ec23582ab056e0d94138423586ee0074012837304c208d423587490c0a01f4400474d804e1d1434d8371157e1d3411d80128e9b0dc455f80250b7e004a013c70b0e8a1a6c39c8aa703f61d0c1b8802508e20e7c3a685bf004d1d4602c8906804f009c009833514c6256431d85cf173d1d3634d839f08e21c2c3a287390e860dc4112823b004e004c1dc833512b22d6c5b1470b8e8a1a6c1d5837108ae2f3426b82610e1611c40098abc8e9700c43d5470b8e8a1a6c36d83710e0a004c55f470586ee0dc423c847b08e61c2c363870483830ddc00e802506e606ec235807d056e070469582708e930eac26b871f04c2121438346c78a4a1b1a34dc36715222a9c34d8a72832b06545cf46d78dae13243734745936e1d0e3418743003a064c0488d5d0da11d0e3a18d4f154d1d0e3418a9106a229ca387c3ab0e1d1ce61b98acc8e3b0eac10b857e8e1f345447b4709839a13c237fc1fb16391bde00e80251abd1bd61b88abc8ddf020c1ff8c688ddb11244d844d989b2187426a41cf839e0df2212c46b09b21092375c405081e32a236ecaa704122a4236cc1cd16d91b56418877c8d8f085422a46c392122dea35cc3b717bd1ac61a6825504a51a8e459802918050cf619e833b0155099e16c826706c50a3e07b828e8d4315040e082c289b313540e084d88cbb114425f465587b60f8c5da465386a204ec6b141f3841a089c40a8499000a00040f98afb1a81034e10280d2875f0ea41d7464f840e241a325c21d0989190601c8d38823b162408e4185830a2e6a04dc21d013518ae5e980b717c914c61fe8563082504766b4853102390ebe1d784bc8877116421d827c826304c437f462197aa2f1a2dcc61f07b22e74610428d855a0aa40b94119818a0a3207dc2a9055a04640b740d781f6035a218c04b07c2157a1d7c3fb075e10c22c2c2d305b206b22bfc4cf098115de16486b0899f15fc2c286f887170adc15481ec846300e42c48d69097a07ec61a40cd8932080433e406f894223fa00fc06f152a007c551868300aa267a00fc0cd042a007c4e88483154a2a7c553858d07621edc2718aa103130e54118401f80de2a5404b80130312253c1cb8a9b0716007c55289ff09420a6c2e68b7b14a906260378a950072062410a8aa5166210cc1be862f160a) (ReplayFast.packedGroup 6 0x2fb42ee863d012633d420a8a6e8b971a0c4c9441597da17843468569082a1aa2278ca6d0e0e1c144c984f1188605341c9868303f61bd44e38901006a172c10f89cc8deb07ec37a822b0a2a24d45c7821f12791bd60fd8931149200d42e5882089e31c2c1c989c9149a24e40e686f509e200d44f7470b849609a2383ca6d13261a2c382899313921a0c383893713e21bd452547078fd22932382ca6d1326024c1cb839d0d061c146a481fb04d229943f4811b13991c165248a5d0fd2271a381cd4b0c86178c65043338fd226aa00bc017049109a63418a4c84232a1454a8863146d040e0ef804100fa040c10881df00f20aac154836104d10ae615c83328c07053c30146f983e62932091c14902451bde1fb892480e700cc03980708deb073437a45d98bb2286237ac03309e1176607b8a708af32f3c0bd45638bb21a9a0fbc3ff028a158a086c2e702b215e42ed8cd70016002408681f68dcf288c53583d114a91b8e1b385670fa915c624e85708dbf1d7c04f46dd8d5a297a2a4c549133d1b6e45a86788daf0af463e42ff8fa20bfc3e646d39ad60e4217fc2ff0fc515c6117879a8adf15bc2b8436b85e215bc1b546d181ee283a2b8c571076506be27081ae8d9f32cc2e68d648d9b080423280d08d930d4c29d43a587460e9434f46c7957616b611583bf093a07fc234869f0bb616b2362c5e301450a0e141808a8b5f05142d746b782722a0225bcbeb096d1ac6526894301ee27ea356c0f714110ff61a883fc8c2f05241ff86168ca72f2c2e68b56813b00ac04e46179486227408988388b5f2f6444e8c9f02e501a615a82b300d214622d6c001165115a61b6856917d90f3e1b6856910d10f361e683cf02490eae28d83aa87df32441f745ab8766165641983908ad70ef40f945698bc609ba177c21505dd0f66125810b042a154c22883d9185d150e2058c0a8a7708a40ff84690d6d035e10180d68a2f3634416855a88c715a42ca856b07650d6e01c8b0d19e607ec09484c509e60d6a1fec0f708c50a7610b811c84a70a745c3424f84a6093c35885ac849f1e84127878687f70eb41fe83fb1a7e12f217ec7970f6a0bf43c7436b8d5a0dac04183b2868b34c41a2414b89ca052a21dc62d0c2d09de1db843a81f3145c07c411d84ee047221ec5b50b550f062248b9081df150c07740ff856603fa150c43d05410a3e29d83c081a712b406940f981f20a3a08ec14f02390826104865281ff0af407f4241857e0aec12084ce8b5b09443c241e585ae2c840f281a883af0abc15f81ec80bb016c05383470102010415682c101d2153c0c7805c802f010415e82ab03ae223c00b805c8b53262409989828af715ec2d485ad0b5e1ee22d4c7a30b521e922d5c693160606a22cec7b30f6e16743da42fb8f421e5c17d87b48b4f006447845a38b4616ac2d785a70f7516ae3d985a50f6d15ee3da87b30b561e821a2c3450af60daa08fc76d023e1daa35ec34b08d502b60b480ac8b471e843d185a30f4d1ace02883bd1a26176404f400d83fa0032356c57105e11aae0b1813b0f29144628880a68bef17e42fb85ed160a1aaa34ec22702c6356a08ac3ff0a5d000e08a882f0006303234dcb1b0c191a1e1b38758844308846b4402b82c600aa339c083016a00ba0dfc47b0669054e0a98485037d07d615382b303da07d2333c2b70c3a2c5a32ec45116610f76250821d0cb9037e1ee80de8ccb114431b464b83fe2522323c70d0b7d18de2c4864a8c570f8c6414617816e09e40a18baa88630f8421884ae8c130f8430f8cd11841180e1f085310c550ce61b386ce865f341c4cf432d8b12053c10e8299065a0cbc19c82f68bd7020c1ff83b2893f0fd424f43d987b2302a2ebc96900f227822e1c433064d152e2a58b2e88d3173c59684688b83051c33f45b781ee00cc148411183fa044208ac059022904460ac82e7025e04422bfc0f7130515e62f68b2d022100b61a8802c8acf12e45488355150115961ac85c28ac702d444e84d68ac303dc14841af95e208ac0d7449f893e191a25cc351177d007600e84b88a6300742984559803a2cda2a7c01d17e9133600e84cc81cb0074072452f803a2302291c01d1849146600e8b7e89eb00742b144d7803a222a1d9c01d076500be00e802e83e3087469a40fd81fa017208acb691825003611382e707ee059461c85db0bda2cb408a800d03e10bd62b882f4899f15046d443d18266153a18cc3fb07b20f42177c45109890a360188035132103f607e801681df14bc5d64043829a310c03f83ff0085035609783188087007405a80430282048444e8173051a039c0778c3705de035224dc40d08160cba240c4af0b1222f223bc31f044511ae00e8bbd0c062bca21fc12d181e2cea212c0310e061fb2209c03108ed0eae2bc85c10d390e3e5378ad702c6277a0cac96700eb29bc07b8a16804b0aec1b4401d804a0e3c00e86d10db601d42d786df0a4606541538b2080eb00941c786d100ea1b6a1d4c20b14dd0e3e00e8565004a007437386db0b4619cc36f43778072321a164c51705910dd615682bd03d90b261648d270cc90dce03583a08627083c1894371806a1faa1b2c1fd1ac10466290811885a30dbc1c74047808e0b421a1c39d11850c9e01c837c8643007c540431d879a34da18cc20510f50c4e01b8da28623018c27a426186da))))) (q (q (q (ReplayFast.packedGroup 6 0x177421c84350c6218f41bd87ef093e0a3a051c0a312ae028c4b380a3040a048c1db81bb12b50ede09180a3012e02644a14123814608144ad80590246028c4a189631272317c2f086110402089c63a896a86bf02c409581590a95048e1af80a381462ae410280a30246297c1db8aaf036e2a121dbca85134a0cd661f80971a8e054440f8246824708140518a5f155e282455a80590d061b0c4d240a3840a028c09180cd141e06ec4fd4123814608140668123066a2b24543839f0df62b1a19ac0cd03762932091c205014603340918ac9150e15ac56241238146033409181bb1519048e09b8c47073e06ec54540cd812e0262051c205014603344f980cd012e048c61f8d4702a2279c4fd8d6d048f05b412341239306033601d8123073e29b453780cd1499048e01d8097024630fc1cf8d4702a205b440f824714522a2454586f10bde18cc68c8a8c824726cc4cd803b019a0e7c4d840a3873e1a0c4c98983007626ac4db89b3136226bc21b84e902c60df431a862f0d022c1457f8b1b01461bc419a82251312115c26d82f30a9216640914205876e08141cb895712ce250c32085d50d02250c64683de888f19042ea868103e632341de8ad4840b0edc1cb894311f6259c6a7894f12720d441028963077a1a7427583df872a25921dbc397076e025c04c8956876f0e5c1afc68311f50cee17a84bc8667102460542f58942111c26c866708d50bb669882f50765083e173820e81af055406b42b98402354a06fc3b90932081c6c7869f0b9a089414d84cf0952037a151c499040e2e02097c5eb094e04ba150c03108be07345e28d1281bf2c6c14d87ef075a037a136c26b1875097e19381fb1665082e10581f684bb12841cf83971a3615f4207855904be2d4412e8b3084d7128403f84070765098e250807f0766101c61f425f89b2199c584425d961e098c660425b89b22bcc0ce82b70c3909261ff8083076618ac2404247849612e434341df8972077a0e9c24b03a5083e1138cc3115d082e316811283cb183c12c41e18eb61d5412a875883bf0d9c0e9c223039e1dd20d7c35909da1e820b9c3c907cd044e04183ff028a02d452187d3113a135c0b982ed02260b0432a80d9048e22f20b0c2030fd9037e2538b9d07d2037a02bc4e1092e08ac1df8351041606bc5d88d5b0c1e18340b181610cf62c1432d84b51b422c6459481e10d5210d402b85910ce211720d2c22b03fe074a063c0c7107d040e0458af70d81017e125821303be085407e826d04e6079415c835f00be040a002c13b041e15d45be4001877e08bc0d28207000a000436f40fd8092077c07e424585820abc082421f98ce2de207ec27304da0cec1518249057e03f444741e586760a8c0f2421189ce15c202fc05f049107960ef821500822ffc61541e1892e306204ec3bd013904d603586b081af04d406b41cf84961b320cec3ad10f9052e1db814a81ff0aac07f412f87be16e208dc2a1097d044629b85a880bb0ad402e410d80621a3a015c155148600aa023cd4f021a1a0c02389cf13aa27744e884e50222241408d89df187a051c67489c08237139424b820b168504464ee8d490d16024c0fd89bf10a2277a023c683021a353c1c989cf13ba21bc4e889d909ca011c1a889df04160e7448281cd04fa1a6c12f410d9a9e046c341810d12ca2a2c5508bed06a2176c2f085ed165a18440888a3d028e30f412d8adc8223353c0888aa0821b1a0c08d812f1a9e01140e7810d028e355461e81fb033a250c6cc8a8c821b353c34181cf03c2310c0fd821f021a06760ce851512cd07860e781e103ca00d438441e589ca253c6748924833b08ac0ce80e1129d07864a189fb18c628a20e7c957150a2a545f681cd045613941a881ce821b2a04086891f1b3228aa086ca8d077e125c086411b825e353c3418d491a8e024c1cb81fb02362a2c563825d1541046e08d822b09ca08443f4858115910676272820b1762219c0ce412f9a9e0e74097839303c208ac0f28bed0bc2184412288db1542011c12ec1af15b909166a788d1153a011c3fa8ad083cb353c423895312be011c0d7897083c31a0c545412f873a353c097839303ca210c02381e083cb13941158bed039a17842ee86110c7a097413e8351153507864b3867d12b504be1ce868307261a2c4a18a87193227ea08dca8d150a046c5434017882a25f40978017098e078447d899b135e08ac5f681630bc218440f286ed0c6e267c1a882450eae2edc3c241e589ca073412e8359136d078609784c7042a0ccc0f0844911362bd430081e50946124c1ca826a866704bc10a84c7076226dc4d88b15135d09ae2ff826b08dd04be4be812f002e23ec4d989af0dfa176c3188395072626c43fb89a48523031c427412f802e04bc1cd88f911f626cc4d589a5092e0dbc01a89af0dfa0a4461485db0bba03dc4c486310b92260c0a28b8a81cb03940824017873e25f400b899b072e0ccc4d846f5872e26aa33ec22b15e2325c40e4581892e19f40cb8001102619e200bc041098e077c1cb839f0dea0854139858111ca005c4d589af0d6a26da00bc21503be09b4139833b0496084c42c80168deb25f41cf8397025f26cc4d5880313610436097810c8b5f0ffc2d744f189c6167220ac4f1072a10521d4c3a91b4110564c985cb13920efc1cf839b127229345328a5f14d6) (q (ReplayFast.packedGroup 6 0x176c2f68011147e341c1e58c17003e285c057829907c2053c06e4011800e025c0018c51071e2b5c1de868313660e744b3824b0216044c0ca810c800f004400380030736023c0198a6d12720a84526403380220214003808f00060e6c256820700660e4c21883e100d22e1c42d85cd01e62c1447781df026100ce0088207006601fc0f9822709d616cc1de896280ff250c544805100fd023e1ce800280ff0ef436181f313f500ce545856b15a9001e0088003073a0e6c1038499006629b449c805100622e1c2ea85cd0ba21a0458285c9000e15cc03f809d14d501fe44b824b0216020c21889f3096229cc44284e90626007a019c2070006154c1ce824b021600cc1c9843100d200c45c380df0b9a0c04562406992b610fc4924033840e00cc0288b870b9a2c1462f8be1142500ce001839d12c624540b1813705060d0a008c003009a0e6c019839d00d20384051868b135e00444d8406980060134019809704820e741c9808f0146048c03f806900062fbc026819300fe025c65284b11aba207c0b68385033e0782091c993135e16dc4c140a3812e23ec49c89631a9e32940b18246811f27ec5448a4d0b6e250a019c0030736025c1ce868311f6264c4d789b10dfa058c2ee89b70b9213a43ad831b02da10c44c14011877a080409140078932028a001c00d14be09ac4d28ab502c60ef40198097002228dc09683f70bee000c5428d8d1579000e00184a1001a220415c4003801a297c55c8033012e2ad41de8163000626940038957064a04b40088a368007003455a83bd00061a0c1cb8a8512ae01440478ab709d606da098ca891a4a28a206ac5cf0c620882006c0d5000e00340018033012e00440b6881f026212841ca825f04c61734582820b04361afc20382cc84bf025c40f893914d60144148420b94761bf4492413194de2b5c45c8a3e81ab023c01980d5000e1a2c4c988fb135e26c401a86d881ab00cc06a80e18d16266a06ac003001a0e5c34189b3132623ec4d780350dfa176c3188130801b003406a8003072a111a06ac00d011e03546268a8a81ab003425680cc801b09ac006408f872a000a006c007001a000c47d80e105d10036003800d133629341058a291286000c019839515161fdc31a862f011e2cf457f80d5064100361b6868311f6014424c820b131230a44d74007872e000e0068007000629bc12f8a6485230ef401c809d18b6176c6ba85cf0c6229542c4835a84bf097c52f4003800e00341058291012e207c59785df0bf6176c2e7803304c62ae44638ab5146e04b400181fb023a0ae654a86ab1579098e2ad8cf3161a28fc4438d7503f60474517420b8066025c008c08304160ffc25083b2800f00342568011000e297c5358a6500b2098c5268265160e0272003c0970022207c006800705230ae4557400787722cbc2ed85cf1b2e001c51b4263819a297a008c033095a025c105400d84d6004413189af133626cc42a803310a609244c4800d133e087408e4011802209ae3458032802326bc4d580591326098c4cd8c5f0bb60ef42568033012e082c4c483f70021098e34189af132626ac13189b300b2092c148803318be176c2f688550492132c197898884c71a0c4c989af02c626ac59785db00661a0c4d284ad077a0db404b820b1962262212fc4a104d5088612f8b0c840b0ee402c8c40824713ac091413198463052019c205026200cc2508a09156a08841e585eb146d0886098803301262692102c13112ae04c452f8ab5141200cc25085eb146e0fdc1af8397155d04c601984a10262081450989f3117217ac4f3420584c604c6102822100a200cc25085eb026233cc2e68b0515fe025c40f809d16ce28ea174c39513610886110820484db00d42b04221812e00cc25085eb103e05b4035810104da0ba411083670dce03dc2b387c485d319ac4c9426d894217ac440801f04da26bc1e8898884d7141414d81fb0c5e170c59842638066024c4c1420584c600e41028033094217ac13589f313ce3174174426b922e243c45c890c84c70814019891504c6260a102c205006612842f5826b06fa24e44b188b912490df6174839714c90ba601984a10bd60e5c15ccac5117228e2135c033094217ac15c88fb12c6249413582211876253c0068942857300cc13186f4840b00cc02c83b90076128404b85eb103e08140988c5a840b025c25085eb103e2cbc2ed85ed040a01fc13183b3127224941f8835e840b26bc4c986f1131106de0e682b8824701440e68d52814712dc2cb40338246282405181230066297c2b08ab48247048c50b8123014600d4537856115ad048e0518123036e0144509864f13e506de0518123040a06dc070856b07be2b52102c12301460144102805517c2293a102c0a30246014436183bd012e026437c41238146081407082e9024628541ca8a0e8247028c17483b9006a0db443a89f30246284a174c0a3040a03841748ad501c200d42b08a6c85d3028c174837d07bf0e54562437d806a0e542b08a6485d3028c10283b907be0ba4535856306350ba601a8561077200d402884c71126353c52a82270d4e2c9c32486b30bb6177417483f30c6218f41be8d3b087219a21efc9af006a15844c94205814608144fd8683130508161028a89006a15845264205840a0ede34189ae840b00d42b085ca8247058c37e8cbd0bb6) (ReplayFast.packedGroup 6 0x5c0018007095a040c6a7836701462b9c05781af151d028e00b8d4f0206000404b8047082a0e6c542809f82c60ef400180a3013e0b12081c683002d028e25c80a281fb000c0038001012e10544b440e182c603dc42e86fc81930d4405140178006001c0008097002e26d2036c001130603243418d4f00da000c504804713e627ec4ff847100ad01b600184ad0736011c03640df87ee15a2066c14702da1d62064c003000e2862051c0030456204204fc8690456028a001c09f0126000a023c001012e004602384148007027c04b8003159229bc0d28ae3072a011a001c09f0d06000c546833514dd000e001809f0d062a346a78a6f00222a8a001c96715ae000c56e40a389ce028a001c39b013e353c55180030d06025c5468ab914de2b8c1368a17008621cc51f409f8002027c4d940a38bbe19842f0868d077e16340b181f90f35027e0008097002e26d4001839b094231441ee8c4f181611444d885eb097a266c4cf8411136e2624088862909de0c2204dc50b09f6110404d408f942a03dc4b240598726299200fc497032900461138b130bba18f402c83b903fa0d4435d81bf1a1d00360458af710d90006008800d0002023c04b801f0132037a00fc00d0002023c04f8a190496084c04b821501f900061ce801f098e003404b800100be2ae200fc4c7001a025c02f80cc801b007c1bc800d01462a3c0648a29151205941fb8397150e08bc36282d08193028c52680a315120e5c5438059003e0de40068a8f077e22b410980e1019200e404b81630ea2317c62d81fb0bba04ec2d7862b0c7a0c841ed866d02362a2a051c1030146007a081c767003d038600f8379001a027c50c876713f5032600f8379001a03240518a8e8193007c3b38184815f29bc0038a70803f03241ce801e80db28640038a16803f000c3634011803e00444b1815900da255c4218841013e24541248925117224e2036c09f122a0e6c1a189651006313c4b3401f81c200440578011003e03840188051077e027c089839b0726000446e88e115ba2b2413e8bfb08b201b2070c011003e03841cd810303360624542419b97da176c5968449093a07fc2b682e50c6e1f4c54a8365146d03860cd801f00220144070406d840a190c0b1823d0bc601b20cdc011003e313c081c09f0206282208ec393141d040e04f8a130206285c24b839b0726285450784dd0466116413b84190409040e04f8a13020627ec43c83d882072fb42f0868d013e084450d40af80022b5a00fc011012e007c2d68a890132007c00885ad1512234c04f8a13077e025c535829d153e04ec19281551486207a00fc0110b5a007c0b1802b013e27ca00fc011077e027c192801f13f602bc4ff813b13e502be04f819b000228543008a16803f004400f83210206094c0fd811d015d040e04b82c1112e079c45c8886815f025c04c8184803f1964008c09f015e004450c8ad9077a007c5528103064a04ec538410382aa05945218a40803f02bc008801f15762b640818a41117229c2081c0af0022027c50c80970c2d007e0578011045a239c4748ad9013e286400f8ae30206290432986031549040e04f84311431007e04f8c4f143100460038031020629bc56b801f00222b7436c8a8c8207128400180970bd6207c0b683930d7e038e2ac833a815f027c057896712d2000c6278914813f027c0718137036e0ef40b18325036e027c071810303be25a20dbc10312c6014404f8be101c5027e04f81a58726000a081c397013d038e0718a6d072a027a071c09f14e20e4c52f819b072e24e204fc09f034a29c404f8a6503c2038c0038003020629ba071c1a5013e038c0db839b14d906de0018a6081c70ee40d281e1013e025c1bc800d0026038c1138a52834b027c0d28a6d03c20a040db41a5877e078410581a503e5082e238809f0736025c0098a5e83e7027c52641e1813e24e41ce8003013e29945388703073e29b20dbca65013f06dc04f81e100b20d0a0f0c6c3036e027c1ce896282b300044b3409f82b20efc02881e11092027a0f0c22f02b307840ac8137002207cc5678961077a058c19241f3802201643618ad883c30e740dbc1b703c201643618ab483c306dc557418580022a320acc037030a07cc25085eb02b22a1c62e8a2882b306140f984a10bd600dc0f08a3902b2089c0ff83a50d3107ce0c28007026e2a346088ac8837707fc0464185837607cc11581b703c22abc1ce818512b507ce0dd8acb03c304dc60841bb950e01643618a88836f06dc0dd8a87037606dc5bd85cd160a0de400680590d86328454941bb96f6173458d8379001a06ec02c86c303c219b456c41bb96f617345828379001a2b2c0dd8ac483c3025c00941df96f6173458281bb845e33220dbc22716f617345828b1306f200343b38aca832b137c3cd4185877e21245b1413186da09ba091cd3d0f6e0d345a98cef0af5044e0008ab8821b0e4c543410389420f7432e829b082607ec2e681cd0fda04f419040e3806e2d8c3a585db0b9e18c40718cf281c32adc55a8abd045e127427184d081bf0e7455d40c9873a2a12057c00712d1028e1bc800d072e06ec565409d89c213744a3407f840e040a034c22909c21a043088b3d163209645918433030900ce2e485e70191007e1cd80028023001c001839d18a2259c028868313662b5c0268a6f18be))) (q (ReplayFast.packedGroup 6 0x9fc15a82a7020a348204ec0c71a52027405480c701d2000c045814f0586012413c862300421442063c08b000623ba045c9390102000c25782ed042208b42f98925011617342e98aff0bf605740df8133018e088c108822d0ace0d9c40682e7154e363454f415d837e25146838a80813b031c04e8977093a06fc4a48229000a24644b68211045a000c024812f12560fdc49c85f302ba329c2fc8d8d12f1027610881bf013a061c4a5839b03c219140c38003000a246c11e809d009204bc496896f0b9a22d41ca8960830f02741cd823d12ae061c10284e1032d061e4ab836d0422078411e8005000606fc0c3894512220124097891f191616c20c3c957087208440f0809d08e208b4270893903ca14ec58682a305960d441ac85d5167a2c8c67681870a661abc0e84197842208b4667409d832e08f41088005045a000c0df82210356255c04e894512222f9c1c984310866250448f86db0d8102761088197037e027449c82130a7508860df8197013a084449c81bf128e14ec1ac8974832f08f4108822d037e252c4b984eb0442255c0f081968443001448d896f047a0844116800317ce0e4c2198961096619e421888b5125900164b180051272084411684f7124900160df8943042208b401b8939026e02342ea86810bd612541088003018e259c4b584ed000a165c284894e825f157c0fb4003842208141e9800312ae088410d4003825e031c001823f093a25da11fc003025e08f624b8968800704bc4b4823d0736084410280c7047e25c42728002847f08142708211073608f40018964847b256c11e839312ad08861068b1c832307fc58e412f837e250c11f821b073608fc1f08211037e04bc15382b3108a20ec0f684eb04ea06445bb412f842208fc1f08939045a04bc2f9808b0b9a2bfc4b18221124904be11f80570102210c097423f92ae08f6108822d0e0108be276882a845b06fc06382070c9508ae27c824c840b06fc4a1410b82160e820dfc0c712ce258c02b80ff040a0e6c1c9810b0bfa11b40df410b8726092c08580ff010208ec5d384cf0156005425882f31a1a0e12102c133040a255a00fc58d0776020403286a519d60e540aa8225034a1a2400f421f8ade0bda10dc0c712cd070e252821a81af138c11f40c7838608540e180d700ae076c26580ff116e0be4125821f0c02227c06383a10f2607ac352844b17a1035e0e1824b0642015c0e181330312089c06b88fa844f150c17740d7840624e409d81c30496255c06383a106ee035c0f58433124a182c26280b90dd5087e1ec86651079070e49c8943042604cc47d89430386083c10f853b044d000e11484590005089e0e1896884431bc448a421f843e25d4272897a843f139c2778972838725ac02b81c312ae250c49c82110a5e258c28b83ff1249086e04083b284270d644b54211826623ea107c943041e015a0acc08102b1083e107852f1a2e210460f420f92c625a44b5858d0417139c09141fd86d605a41a080aa81af00e404680cf0baa17341128b3d15fe035c055413383fa04cc04989668267015c34589151a9e253c379892502661264173830512d5081602a88fa83fb1a0c4a141e583fe08a40f2411b8236025a0fcc39b00d907ce34180c883cf0e7c03641e588d207920f0c0390062255a09ec403111a16aa09cc13913f204ec4c34139827204f44cc41df99e62f145e341c3872614bc250808105ea0ccc25e41bf92ca25ac4b486b512b506de15e80610c8d069620e841f07e20fa42ca82cc833b0e2c133419b8b1a137c3db40038006002c35c4197832e2bdc322419580d604020c2c47b090a206a0b2c34908d50566250852f015206742ac815882c7282c50686b5140d056668684bc829b019436941318c8e01840b781c2805b03dc0164011810a004208dc39301bd044e31087f68223021420a86831a9e001c04f84e10cfe051c67480e0820713f465f409b8136181c05b844f0a45000600085d681fb00042a240e18002270206fc00113b1033600089c8819300044be40af800226fa051c00113c1027e00089d0812f00044ea406d8002277202bc00112090146000886e808f000443540438002276a006c20d001900ae00089de802f00044f140078002273a001c1ff08ce052a000c007002e011c1cf8017000e028c0218097000210546a7822b00061384015805117da17843088bb1153d01460218017000e011c23880970002353c20a8003129e015c4ab40438056040c54440078006001c56c802b8006001c0368017012e010c0648a41005602bc04f80511a9e083c55240c980da005c62181fb012e010c01580af013e0ef40018001014610540648d4f152a037c517409f802e01b40578003000e025c341826900862a3c37e8a290146178c1fb809f150902be03680af002e05343418c3f128502be05780170006001c1ce80a312d102be0368017015e053461f40af802e01b40018007012e255c4b480fd00861bdc1e740a38736011a04fc131000501b600b86830002025c0578415015e005c0368d4f013d01b60b1801700da0ef40518c3f12861ac410f8d4f0d6d028e00180a3077a01b4057849706da21c400b8147145102be00184ad015e005c6a783670006001c2b38a8f02c6005c6a78003019a13b45fc40cd82c6005c0368003000e025c5538139019a038461f897a8147) (q (ReplayFast.packedGroup 6 0x17ac00383ad084e049c2b784aa8053000402b808302aa059c01485eb012204a40a4840f0112051400080790202109c2da80ff08561a0c2cd8003045612ac22a85010726028404b859d0116011c08f8153155600ea04bc77915c2025c3f087c908fa1f7204bc0970f8e11e43e5409788f612143ef4089800217ac02b80ff00f234742f880888123001c00085eb00ae03fc03c8531014a34740448cdb07d9022e04584e309d229f2045ca7909be29da023c1010006027408f87ed02a600ee2bf809f135900a6000840d0052008467181fd000e000407f8167081a00a40108ce30ade17ac04180570956140c44f82c28053000403c80ff02ce0f1c04485eb0706015c01480eb085e041a014c00102ce020c02b807901fe0f1c04485eb008e0ffc206838307022f4c20586e1024a00a444f809100761614063403b800201e40018aa702721de401d4089800217ac1d0842b03d1015e00080ff00f2120c0c4805f00ae17ac0ed8c610c5a128c21580ef07020e843c9839080bf000420081c280af001c000808902ce020c0c4848301fe092c23185eb0d060ffc24a842b011607bc04b80af042a089c050843d04e62ebc2d381a909ae1bac219812914da015c4cc84f1132d015e02f8a6100ae296a057c001031201e41c380a3844e0e8204bc0971149022e113808a813f26c406b89b4813b000c2e685d3163617ec0be80f70bb2023c13e8a0e8117000403c808903ee0404041818901fe120c2f5842b07fe1a0c0fe816702aa000c1d0879303d60e4428780ed09ae1bac094821501421314139834d013a1ab40bf85f90b9e027c54b8a99153e022c553409f898a0bfc0b089a90dda138c4d3409d8866311401a84330afe068c0bf409988e611fc3ef40898002029c010808903fa35da044c5890111025e07e889911461ad445040898002029c10b802109e605240904083800208dc0b480aa81031a0c42a406d849607ba02fc001000e11c403c8a6b14ca29cc1dd80650d4a33ac2c684e302aa08943cd868d0726198c0d2405195922b1c2758a86808f000407f83370956140c2868bd080871cec39982550e5500ee000807918c900e623280d301a100ae1ca8a6c802f16240f8401394da2e34537400781020006003839f0001001e0158001073611c404980c90026000c015800108e200e404980c9095a005c263803b000e011c1e085c70c760c3c0d88b1d1206072428e845b1a760ed402140478056024c06a80c8802f028c015800101260324003801709ce112431b86c9013d00b62ac84bc8003033401c838700760de41d08001008e16bc028801702da00ac036802d0086207c12e80a30762163427187f280a300ec1bc802b042a00b2023c04700760f4c01580930dfe0322023c02b08161034000803b00720e1c1bc83a1008e335426083b1002e12942cf86a300be2d1c1b38a430659011e01d837900720e1c1d0869300021814485403b8056000462780968073046c01d802b094234542f580930192011c06f80e1019a04b462282310866005c04f818d182a2f0c1aa8338805b00ac04980c90002011c0288097019a001c02180170492020a015c00100561a2c064402b805a00ac0668001073a000c018839301be0dbc02183b50862038409683f70d9d00b60158097005a032402a803900da1bec0034039873e00e2041c51701c100e60158097005a032401c8055000d00e6001802b012e00b4064836d0002083422f85d50b9a2cf401c80a3092e010c64580e110521f4a01cc097000600ac01680c908be174431987f700da1724106824b007200041ca8b1d01be0f4c0448371009203cc4778b35013e088c1a280e105ce033c128880e805b1a2c0004011872e000a000c00107360004008839d00050046008808300d602bc0808b49019a207c07b86e8802300b406f800100da02641ce80030022014c05780e3013a205c064409d97c2033204cc001073a044404c8003005a02bc06f809d019a014c5f081f282230e7408040e3808e0144258409d800600b400080af01be00ac00386cb039a032458080cd033e1a1204cc02d0022000425080e2802300b406680990006028c00880df193202ba04cc39d000100b61c98000802307e4000c0cd015e000400880a3000600b40648cd30077027406f402d8126044401540118002000c07b8101012e010c008816d103e03841fb812b0f7e2e0c0648151013e1a0c01680068023000c07b803b0bd612840158011019204dc6b285d10b920572008c5eb094200ac3418007002e13b46a786e28003025c0008043002200ac0c380c90132052a0c3c03b1a8e0e7c070806d0de210dc2f2414b800e04dc67985d50d0232340f340118086024c25080c90bd6207c63780e08003025c01d80010022024c0648137010e1754346800701460e5c1cf80df029601b2008c097073e004406481370056311c03640118022028a000c06b073e061c06480110001061e04b805f013105761b8813716f6311406f85d108660e54319806d0fee077c0158c15000d04ce01883b51a7602241bd83d50cd1048e3eb84790fb5031e2cf8b6b08d502761ca80a3008601b400b808b8b1a138c091405784060dda009c013012d000e0018056800b22140a48417063202e464886388007001448a82051272022c001821b037e027415782bb109a0da40d740038006) (ReplayFast.packedGroup 6 0x361cd839d0006013c0068992809f013c02cc39b0011013e02c81c1003100ce00f810c804b0e6c00f8025073a000c1c98073009a3474004806d053e019c59f8033009e2f4c09a4081803e266a027c01f00f20e740048025072601cc0268d1d00da0a7c1ba800316ea00cc5e980290bb206cc027406d8d260d740364079873a0032039c0011af211b403185be80db000400f81ad18d6062c32340698002007c0db40678002018c0dc85be80c3007c15582b706d101760e6800880af001c00086bd02ca02aa02ac033001100366a7800c809f1b44532403380661f743f084750fb100ce04c8122805315fc4c940259a3a0e741cd8007003e102c370802509620a9c15981ed02ed009600f82af03ae00942a0853f053e167c47a4019803e2932006c007003e1704176868b0202003451486b10cae2a02006c007003e1704176868b0cfe04a40498b11000600240e6800d1446004c52a8a5f05ce10345398367102e0d4c0cf87f8801b007c0048003039a040400689e7145e1a1407b83510716099c399400d800600240e681010126003455189ff171a1a1407b80b1152a067c40b83d300e5003600f82e706a21d840ce87908013001c000800913621a2c00686f3154228f453682ed05ce0064080808f0e6100660008b1100b60174288400d8012353c4d8400994da236c46b8009001a2b746278249156e28f42ad85cd15fe00545508d0715a90056003821d0135003600f8ad5151608340048049003217542e6801515fe2b7c006806905322a8200cc01f151608346818b0d147a10c455b4015800e2b5400488db11ae17342e98aff0bf600345508015147a09e41ff81430ca9005600f8a8b1b1a2b82006c2f91a0e07dc51e400995aa28540048c711479002600f8a8b11b6235c2f5800907a6003456e8cd903222ada006c00d073a013c55b400d803e2a2c1068a15199a174400483d3026e000c04780328013007c00085eb092a0ffc50a81371516236c46c88d511ae002400c8015008201340018101011e2adc6698cf3158e174c2fd802915ba08340068adf094e02b402a8aa106d60d4423040558292221402a87c0801b00041068cf30ba617ec2ea86110d0217341b683bb1632138400681d90b7a10d421c857907e60d442b24029803e2a2c6308d4d1541002600f8001142a04dc5458029156e33cc2ea861100122b74630811515422b7c67c84e715c100260008a1500522adc46d88d7095a013c001808f19a62b1c0328007003e04dc67985d10bce172401b8085188a2f8403884330012071c44182351afa0a1c5e481a9110a01560448416809f000400f8a15026e2a2c67985d30bf62e240aa818115c100a61ce83930006334c563401f8002007c02780790052028a027c189003d00a600080ff003e120c0148395005900ee2d188ec803f0004027802900f2000c02a839b0726007c511803b14da299411983f714d500ee00f8055007629c200fc05500760e4c02b8acb0002007c0278079000600ec0188061025a021c2e68499116a2b62030c029148100ee1c9839b0075015e02a804f092e0e4c01480571472019c0364057800201e4001801f073600c40148057147a14a46c74057800201e4001801f092e0e6c018812d00ce021c2e68b1b04fa2b5202ac04f003e01540148a370002007c03c80030062297c55e812d010e17343268ab500c2015c55d4067800201e4001801f0062003a027c04f01062b5c0008067009e01e40018ab915920e6c56e803b15c609f431f866114de0184572404f80022b940148a3f003e29bc56b855b0b9a174432685c900c2013c11d8ae280cf00a451f406187761634697404f8002007c03c80030b7e01840278cf0803f1a0c00080810906007a016c00100ca1a94288802d01e2019a040c081076d007e00f89b281031a0c00f89b3000202044da83bb01fe00a44c489ab07ee01941c983950d4a12744d2815506da00b41c883e9083500b600388b7085600b2040c9b50102007c0c489b2810326c40008081005201e4001898d07ee0752040c00100f20cfc001401f803e0eda030c0010052018200fc001000e1a0c07f802900f20204032839302be1a9428880f100ce0e5422b842b059a0fc44da8001072a33ac11280790776007c4dc89a909ba0db432f40818d0626ac040839b0d0626943418993000201e400180350d060ed41b7809107ee12641d38cb310e2267c317830b13050246341802913110206014868313120004341803b00f2000c1fb8081136a014c10c89b0807700ec00040618b7e09c405580610195022e1568c6c8113141c27e858b16e614d2041c3931571020634189aa80db2b141c98ab500aa0eda014c02900af015c000823b01560bcc24481c480af00040af803b80f2042a014c05700520e6c01d806d000201e40238677010604045ba81050fa609c413982e30516031a01dc001010200a401d839b0106166c02b807900061a0c1ca808915ae29bc57189b3159216346698741142e05143a9813b02f22a8c1b087a6811302240cd89af00aa2ad2044c9b500aa2aea040c0290736015c036cabd15ca1a0c02a89b6807700ec023c00100c2059c053403b8002015c0418029073601b407f82c311c6231c02a80808053092c0f7800100f200a435280a70042005401d8639074210341c2403b8002015c01480a70042)))) (q (q (ReplayFast.packedGroup 6 0x6427681c70d1610342078057032a1ea42cf804305ae0bf43c780c313d9019601c8073008a19fc58880d714e60064276840f00ae167c57c880b0ff61684404403d8ef21cca01cc03900b600f40478193194a025a01cc00506e6170433f806501be0344082816f01e202644198038808b353c0718045162201ec02d808f012f041404b816e80f7353c3458aa3032a01d404f8a6f00320d44399400380f6000a050c1fb162201ac10380c903fe01aa04cc40701c1025e0738115031e000a023c04701520b0a042c0410005020616d88be80ff0aac15480a480fb016c044406b80ae01ac4db808110a6215403e810d029601bc202800909de167203ec993010226dc1ac89b309da08043d0877d023e060c04e82dd0b3901ae4db89af136a16341058080809f01ac04b4003809e000a03dc1e3000501e603d800280ef01dc0014073873e000a01ec03d000500fe01f800280830104001405b80b6000a038c4ad075101b60ef801880bf2eec00c405d8226006200fc0b5003d01660958b9680ab061c0b6405399760062027c05b00f901361cf817c8097073400c403980ca0e42016c2d9013900a603a8029041a1a5c36e4025845616ec1f34019807200641ca8065020a037c068804d027a0094016805f18c2012c178814d079a34da016c39501a21b5c0164025807200641ca84a10dde0092026c03900320e542aa806f055603f201cc019072a00e4054801900ca041406f80d100d600cc1bc81ef009a0eb42698391065203c407683c707da040c0278049052e188c06d80fb16ea22ec0a0839902fd013e035810100320344032839101e20fb427e81350a9a0152026c01901c20ffc012c01900ca0414068808b0236042c04e80248097103c085809f018d00e600c80d1029a0c7403485f101c1006600c804f0d16020200cc04f013200cc01c80530032012c051812d0ab609845a58c450b9a174428e8aff163617240d88371009a0b3c07a83eb06fe0e241c683a30a7206d4348866f0cea194415283d702b60f14087404b807207bc02580ad0491012e2f58495016a051401980350092032406680b11b2a014c01a836d06f60c9c5ca85c51636012a027c039014d013657f851d076a22d413d838908461574147404b8a3a014c1da8d3b071216f421083f5051d00e605880990072020466980188073014c00c83e50b8e17b437885c1014500ce00280ae804b15540634023875a161c08d84bc803704340c04007800e0caa006c11f05ba0282002c01b001a0014040400d80b200942288005003626cc275839d00060734006839b072626ac10083810ed210cc00184eb039a01b44da80a9034204940cf8b75091e025c3b88777009e1dfc16c80c318b20b2200dc39b00f100161cd839d0006001402e8033015a0e6c004802508a2110c229839d0006014c00d81ef000a0034042843302d2187c19080ab02761254011807302860fa401c87ed0baa17343408b1b071a11ec25980c880470c8409d807f0191006e002839d000601640e680a7073a000c0028059039a00cc1ce800319a60032002c005073a000c018804b001a008c00d8005009a2dec065404d873a366c001404b8ba21724592803280470014006839d000600c41c98099164a006c2e385cf07c207bc001802302d2091447740238642041c5cf401b88a20092002c39b001200941c0802508a2006c08e800d073a000c0188075000a07fc1838aa3011a0d442ea85d10ba618442e485fb04ae2f040bd822515920554077400580360474006839d000601d4080839b004a0134221839300e2171c2e7872b02be008c0cf815d000a130c3934023873a000c01881290375007e01080b302a5006e1f08393009602141cd800d073a000c01284510036008c59a88ef003e04b409d83310d9628b200fc1ff084a014c00f82091535008e012845100960e6c1ce8625019e039415782a705aa05a404d81a6803700941f0804b073a008c0cc801b025e22ec047411d82620e7400186cb023904c61ce800308be17442e4800d01ee01c2028c45f0a5608ba00fc01f00a100e600f80388003007c0988000829b007c0a68000800f001c10f418783fa00020c1c01f08ed059600381648303007c323800082ff007c5e4413d800e04f20bec01f041d05660ac800082ef0fbc000416d800e0bb2072c00701c905a6003860282cf15e40004135803e04d20b0c00708c5057e00f81d682bb007c0fa41538a2200020a5cc1f0001050e0038608824f007c2b34125803e0dd2091c01f163d048600f8ba2803b001c00e411f867a000208dc0070ab10456003854e8223001c266410d8a5e0002085c01f1521041e00f846481d303a40004105868e000207fc311000103f600f8835000103ce3c9800081df2d0400040e38de60002070c0070f9d037e675800081af007c6ae40d5800e1462069c00709e903463528000815302a400040cf803e2cfa066c01f1151018e03180008197007c4fe40c9803e2a32058c01f151102be00f8a84815b007c45640ab800e0eca053c01f13f5029600f82428147007c51440a1803e0d8a04fc01f06cd027600f83688137007c1114099803e2a1a04bc01f03d9016e02d8000805f001c017409181560002047c0a7000102262df800080cb01940004083826e060a039c01f151d01b6243827c809f007c4cd82010e59) (q (ReplayFast.packedGroup 6 0x400c8a23002629bc5358499116a0e545324007800e003400180e9117e0b7c04080030032000405086d50ee9001e006800301d222fc16a82a9055e02040ca800f016e012400a8007003e0372003c03f07c62e7405585eb0812001a00ac00301d222fc16f82a905560abc0ca80a5030203fc04884290bd6109c21d400f801a000c0ca868b0002026a006c001001a003c00a80170d16026c006800f002a005c00f8d58802f000c07b81fb0032001400080750d5a284c01a87790072026c276806b0546145c2b989e70e02221200ac0010016003404d800300d6003c0fd8019002a2c741e988ef00ea29cc276874f018227ca00ac00514bd00460388a6a801f0034000800f01a6004439783230a5a162a008c72700220be4181809f0e6500460078011001a295400a84710006006418f8733002e1cf42488042802f05c439d40158c361cf4004800300961cac0cf873708fe1cea007c011001a1cfc00180570e820054399800f013d00562d08a7280230034001801900220be402b8741001e1ccc1ac8357002e1cfc2ab801505ae0f0c39e401580ae1d0400b873f0aae000c00c800d0022003c399835706b20be4393872f0756031439a8403002a02aa00bc01700060064006801100ae1d04007873306b20be4393800500020c8c590840b0e5e1cf406c8735018a2884506805d0aed005e3938003001a004402b8741001e1ccc0ba872900320d5c17c808b0212005c18a832308161cc4397873505d6184c08c40178e4e000c006801100ae1d04007873302ea1ca404585eb000a221400a830d05260a540b9401580ae1d0439f8557000600640068011001e1ccc1ab834f06b20be400280010e5e146c1d5858f0176131c012400f85f200b402782dd062e0c7c395873d0e5e1cfc0258db0801b000c00c8001012a003400781cf0e59004604f81270e65003e00680030032025403581ff001e1dc43a38011013e1dd41818a54801f000c00c809500d607fc3a38011013e0b5c3ba80570efe1e0c2d28a72801b0254007800d0e8e00540358011000a0a6452f81dd13e5005604a800f001a1d1c0088771017e0be416382890c3217d409f810900d6005424d80d9169d0056001802d009e1d7416e804b0d2a1dfa008c00302f21dd408f802d013a1d7416e82d300961dfc07c8770801f1cb4006c0010141002e0008038800701cc001805b020a023c03e803f000200e403b80790852059430281230bd6168c0058181094e02f40858673022200bc11c82d501d6045c05c844d02722a9c20b832a801706f433983f88007016c082807d00060484042400380fa0594008805b011e000c2f584d502a610b402081148007016c047807d1066002c0018041012d002e00080a10efa1dec032877f08f20022001c3ad00fa059402d8105007e000401c809b0292000c293804f0076011a001c04100050006022803f001a002c0008069002e00042c4801b00c2009a005c10b00162b9c01f800d80021624250810d1a2a0fea005c00b03fe00042c4800514c62b6c1b688a5093a00fc58685d50b9a2cf4645821d0c6e113c6768a23098230c41728c6102920f22005c1ff00160054007800d15b5005601f8005000231841e980150492286a00acb1d1195003e01f8001111200544f5400d83fe002c0068031093a003a006c4c7007e0014000805b009a01f4047810503020584034807f02de1a8415f8adb00223184124870102c5002e26381ff000200dc09b808d0baa174459e85c91646002c1f2805b00fa023c082818100d205bc090806102921132000c06300be049c04f800d000a0004256855500aa03cc02b8089020a008c00881591af200f40908762807b1e840c28008804700f43d187a10f4e1e943b185130046151a031c00d055a0aac00dc00501e6054c1ff801a804303dc509400d809a0084238805f095a015c0068019091a122c248812705ae1d8c3d087a70f1a1e743cf81c90a3e132422d405f94d6000401f805f004214f403183af0155018e02f804d007e018c0108a73000212541d68067044a01fc2a88527088a04a426281fb00320014049828d00d629c4273808d19fe1e6a033c05f009a0064010809f0922093a02fca73013e00040134055818e167c1a5834902c2164c07784a1021a096c6734027800a015c079859f011201bc03f8554803b13bc02f4001880a043420785830156007425d80550a7a2c8415582a906d6009c0004055881e008459884bf0b06001402a806901e6054c0c082bf004d008e2ab816a804300fc0318395004605dc03d8583081e1014205811b003a12ec24980670036008465486270576000203dc03f00c6027c0b0859f154e015417d807b024e29ca03dc79f0f4e13245734063821a345c0a540238a82008c01f83950296201c23780630111008e25185410a1a008c055407184ca175434081ff09c2337c2b98497163a0f4c2e6836d1916288c4428a7300e22952032c0390d2615342aa82e10dc2149430d808b110a026c0d4404f823e0272016c11f00590116049806a807f00fc02d804101a900fe15382b1013a13fc2a881ef056a09fc14288bf112a23ac1ac80c7081e102c01f861510ed00fe06c80dd117e00fa01ec067009d00e6022803900e601943458d4f032a006404f8127035e00f2032c03900e60114032867f1a9e2c4406b805514e6) (ReplayFast.packedGroup 3 0x53c004802900da01aa00bc0190005005600280150016269200ac00500022ae4001800d0066001c002845f0b9a2bfc00a814f029228dc50486f1156900560028007002a051451b8abd0066000c22f85d30bf600340028d8d156900560028a09000a2a54019800308be174c2fd83fd001b001452f800d0023002c035400d8022000c01a80070252021c00685cc8023000c01a836d0032001c0948001028e051403581ff010e17342e88b1b0c6629ac58e89030a3a29bc008801514ca27cc44983b502660fd4367401580060064003814700d607fc2f5849500a600aa009c77906e22b32007ca1714de020c572400d8006))) (q (ReplayFast.packedGroup 2 0x279a005c03506e205ec0b38a3902ae056c46788cd141e01642f486e50a4231ca000c017002a000c0038129001205440358cf30ba617ec0a7800100ea003a004c001002e002c04f800d024e074a002c009001a00140938003002e005400080110df607fc00e8ae4800b000c00b8015000e04a4002800102a2) (q (ReplayFast.packedGroup 1 0x600a800d0006005c0038129001205440358cf30ba617ec2e885e70b9217543088149029e0be41ac8001041a014427681cb0392002c07b80210a2e) (ReplayFast.packedGroup 0 0x1800702520054002800902a2053c0358cf30ba2172400083950025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21292 : (runProg 6 (evenMask 217) (s21292,get4 s21292 0) p21292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h72 h82 h85 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2476 104) 110) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s21292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5405,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1099 21),Z7244,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u101 Z2322 101),Z3512⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z6245,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7636 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2660,Z3816⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6733 u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1510,(R u121 Z2935 121),Z4198⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z6908,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R u100 Z1752 100),(R u110 Z3194 110),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5853 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z7291 u128 128),Z1141,Z1141⟩,(R u57 Z2490 57),Z3589⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6336 u80 80),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1362 27),(R (R Z7714 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u101 Z2729 101),Z3862⟩,⟨⟨Z666,Z6768,Z666,Z666⟩,Z1543,(R u57 Z2956 57),(R Z4712 u120 120)⟩,⟨⟨(R u82 Z924 82),Z6988,(R u82 Z924 82),(R u82 Z924 82)⟩,(R (R u100 Z1868 100) u108 108),Z3268,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z6002 u44 44) u108 108),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1195 u85 85),(R (R Z7381 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u82 Z2574 82),Z3649⟩,⟨⟨Z472,Z6528,Z472,Z472⟩,⟨(R u91 Z1392 91),(R Z7767 u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2803 u102 102) u120 120),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z702,Z6820,Z702,Z702⟩,(R u91 Z1590 91),(R u121 (R u91 Z3040 91) 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7061 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u57 Z2067 57),Z3339,Z4906⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6100 u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,(R Z7451 u80 80),Z1228,Z1228⟩,Z2626,Z3754⟩,⟨⟨(R u27 Z518 27),(R (R Z6643 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R (R (R Z7829 u44 44) u108 108) u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2863,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z732,Z6854,Z732,Z732⟩,Z1643,(R u121 Z3132 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u82 Z1028 82),(R (R Z7156 u44 44) u108 108),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u110 Z2161 110),Z3388,(R Z5051 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5413 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1109,(R (R Z7250 u44 44) u108 108),Z1109,Z1109⟩,(R u110 Z2361 110),Z3524⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6292 u128 128),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1328 u18 18),(R (R (R Z7668 u44 44) u108 108) u111 111),(R Z1328 u18 18),(R Z1328 u18 18)⟩,(R u100 Z2676 100),Z3822⟩,⟨⟨Z618,Z6744,Z618,Z618⟩,Z1526,(R u121 Z2941 121),(R Z4300 u120 120)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6925 u44 44) u108 108),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1787 u36 36),(R u110 Z3204 110),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5863 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),(R (R Z7336 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u121 Z2523 121),Z3614⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6465 u44 44) u108 108),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1379 91),(R Z7723 u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2740 101),Z3874⟩,⟨⟨Z671,Z6775,Z671,Z671⟩,Z1548,(R u121 Z2976 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u82 Z931 82),(R Z7000 u128 128),(R u82 Z931 82),(R u82 Z931 82)⟩,(R u101 Z1898 101),Z3275,(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6020,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1200 u85 85),(R Z7424 u80 80),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u82 Z2580 82),Z3665⟩,⟨⟨Z481,(R Z6566 u128 128),Z481,Z481⟩,⟨(R u27 Z1398 27),(R (R Z7779 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2811,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u110 Z707 110),Z6826,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u91 Z1597 91),(R Z3075 u44 44),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z995,(R (R (R Z7075 u44 44) u80 80) u108 108),Z995,Z995⟩,(R u121 Z2096 121),Z3353,(R Z4948 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z6141 u44 44) u108 108),Z139,Z139⟩,⟨(R Z1248 u72 72),(R (R Z7460 u80 80) u128 128),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2642,Z3776⟩,⟨⟨(R u91 Z546 91),(R (R Z6648 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1456 21),(R Z7843 u111 111),(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2870,Z4054⟩,⟨⟨Z764,(R (R Z6867 u44 44) u108 108),Z764,Z764⟩,(R (R Z1657 u80 80) u128 128),(R u121 Z3142 121),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z1032,Z7185,Z1032,Z1032⟩,Z2170,Z3432,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5499 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1132 82),Z7261,(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u110 Z2374 110),Z3550⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z6316 u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u82 Z1344 82),(R (R (R Z7672 u44 44) u108 108) u128 128),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R u100 Z2693 100),Z3830⟩,⟨⟨(R Z642 u5 5),Z6752,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1533,(R u121 Z2945 121),Z4352⟩,⟨⟨(R u82 Z911 82),(R Z6936 u80 80),(R u82 Z911 82),(R u82 Z911 82)⟩,(R Z1817 u103 103),Z3234,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5871 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z7349,Z1167,Z1167⟩,Z2537,Z3633⟩,⟨⟨(R u1 Z411 1),(R (R Z6508 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),Z7737,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2768,Z3879⟩,⟨⟨Z676,(R Z6781 u80 80),Z676,Z676⟩,(R u27 Z1554 27),(R u121 Z2981 121),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u82 Z935 82),(R (R Z7018 u44 44) u108 108),(R u82 Z935 82),(R u82 Z935 82)⟩,(R u101 Z1903 101),Z3317,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6068,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1208,(R Z7431 u80 80),Z1208,Z1208⟩,(R u82 Z2586 82),Z3708⟩,⟨⟨Z499,Z6588,Z499,Z499⟩,⟨(R u27 Z1403 27),Z7791,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2830,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u110 Z717 110),(R Z6834 u111 111),(R u110 Z717 110),(R u110 Z717 110)⟩,Z1620,(R (R Z3101 u108 108) u128 128),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z1013 u18 18),(R (R Z7121 u44 44) u108 108),(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2112,Z3375,(R Z4998 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6153,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z7472 u44 44) u80 80) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2647,Z3787⟩,⟨⟨(R u91 Z557 91),(R Z6697 u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1495 u85 85),(R u57 Z2918 57),Z4142⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6878,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7193 u80 80),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2276,Z3446,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5695,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R (R Z7276 u44 44) u108 108),Z1137,Z1137⟩,Z2398,Z3569⟩,⟨⟨Z317,(R (R Z6332 u80 80) u111 111),Z317,Z317⟩,⟨(R u82 Z1350 82),Z7695,(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u37 (R u21 Z2710 21) 37),Z3840⟩,⟨⟨Z647,Z6761,Z647,Z647⟩,Z1538,(R u57 Z2952 57),Z4548⟩,⟨⟨(R u82 Z918 82),(R (R Z6945 u80 80) u128 128),(R u82 Z918 82),(R u82 Z918 82)⟩,(R u100 Z1854 100),(R (R Z3260 u111 111) u128 128),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,(R (R Z7363 u44 44) u108 108),Z1183,Z1183⟩,Z2558,Z3642⟩,⟨⟨(R u65 Z450 65),Z6520,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R (R Z7751 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2784,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z683,(R (R (R Z6786 u44 44) u80 80) u108 108),Z683,Z683⟩,(R u91 Z1580 91),(R u57 (R u27 Z3014 27) 57),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z7033 u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1971 37),Z3322,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1224 u8 8),(R Z7441 u80 80),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2600,Z3721⟩,⟨⟨Z508,(R (R Z6639 u44 44) u108 108),Z508,Z508⟩,⟨(R u91 Z1425 91),(R (R (R Z7825 u44 44) u108 108) u111 111),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2856 u103 103) u120 120),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨⟨Z726,(R Z6847 u128 128),Z726,Z726⟩,Z1626,(R u57 Z3112 57),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u82 Z1019 82),(R (R Z7138 u44 44) u108 108),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u110 Z2148 110),Z3382,(R Z5043 u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z6208 u44 44) u108 108),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7484 u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2652,Z3810⟩,⟨⟨Z582,Z6722,Z582,Z582⟩,Z1500,(R u121 Z2931 121),(R Z4174 u120 120)⟩,⟨⟨Z789,(R Z6882 u128 128),Z789,Z789⟩,Z1712,(R Z3181 u46 46),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7201 u80 80) u128 128),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2299 u46 46),Z3470,Z5352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5408 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1103 21),Z7245,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u112 (R u110 Z2356 110) 112),Z3517⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6265 u44 44) u108 108),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7640,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2662,Z3818⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6737,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1512,(R u121 Z2936 121),Z4206⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z6910 u44 44) u108 108),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,(R u100 Z1753 100),(R u110 Z3201 110),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u85 85),(R (R (R Z7300 u44 44) u80 80) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u57 Z2493 57),Z3602⟩,⟨⟨(R Z326 u5 5),(R Z6344 u80 80),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1368 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u101 Z2732 101),Z3866⟩,⟨⟨Z668,Z6770,Z668,Z668⟩,Z1544,(R u121 Z2973 121),(R Z4716 u120 120)⟩,⟨⟨(R u82 Z925 82),Z6992,(R u82 Z925 82),(R u82 Z925 82)⟩,(R u37 Z1879 37),Z3269,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6004 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z7382 u44 44) u108 108) u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u82 Z2577 82),Z3651⟩,⟨⟨Z475,Z6534,Z475,Z475⟩,⟨(R u91 Z1393 91),(R Z7768 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2804 u102 102),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z703,(R (R Z6822 u44 44) u108 108),Z703,Z703⟩,(R u91 Z1591 91),(R u121 (R u91 Z3041 91) 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z7064,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u57 Z2070 57),Z3341,Z4910⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6109 u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R (R Z7452 u80 80) u128 128),Z1229,Z1229⟩,Z2627,Z3755⟩,⟨⟨(R u27 Z522 27),(R (R Z6644 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),(R (R Z7830 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2864,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z733,(R (R (R Z6864 u44 44) u108 108) u111 111),Z733,Z733⟩,(R Z1653 u80 80),(R u121 Z3136 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z7157 u44 44) u108 108) u128 128),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u110 Z2162 110),Z3390,(R Z5052 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5414 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,Z7253,Z1110,Z1110⟩,(R u112 (R u110 Z2367 110) 112),Z3525⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6305 u80 80),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1329 u18 18),(R (R Z7669 u44 44) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u100 Z2681 100),Z3823⟩,⟨⟨Z628,(R Z6747 u128 128),Z628,Z628⟩,Z1527,(R u121 Z2942 121),Z4304⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6928,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R Z1788 u36 36),(R Z3206 u128 128),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5865 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,Z7340,Z1158,Z1158⟩,(R u121 Z2525 121),Z3615⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6466 u44 44) u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1380 91),Z7727,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2748 u85 85),Z3875⟩,⟨⟨Z672,Z6776,Z672,Z672⟩,Z1549,(R u121 Z2978 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u82 Z932 82),(R (R Z7002 u44 44) u108 108),(R u82 Z932 82),(R u82 Z932 82)⟩,(R u101 Z1899 101),Z3277,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6026 u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R Z7425 u80 80),Z1201,Z1201⟩,(R u82 Z2582 82),Z3666⟩,⟨⟨Z488,(R Z6568 u128 128),Z488,Z488⟩,⟨(R u27 Z1399 27),(R (R Z7780 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2813,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z714,Z6827,Z714,Z714⟩,(R u91 Z1598 91),(R Z3076 u44 44),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1006,(R Z7078 u80 80),Z1006,Z1006⟩,(R u121 Z2100 121),Z3359,Z4949⟩⟩,⟨⟨⟨Z141,(R (R Z6142 u44 44) u108 108),Z141,Z141⟩,⟨(R Z1249 u120 120),(R (R (R (R Z7469 u44 44) u80 80) u108 108) u111 111),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2644,Z3780⟩,⟨⟨(R u91 Z550 91),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,(R Z7850 u128 128),Z1470,Z1470⟩,Z2872,Z4122⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6868 u44 44) u108 108) u128 128),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1658 u80 80) u128 128),(R u121 Z3143 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1034,(R Z7187 u128 128),Z1034,Z1034⟩,(R Z2193 u44 44),Z3441,Z5116⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1133 82),(R (R (R Z7273 u44 44) u108 108) u111 111),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u110 (R Z2380 u102 102) 110),Z3563⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z6321 u44 44) u80 80) u108 108),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1345,(R Z7680 u111 111),Z1345,Z1345⟩,(R Z2695 u120 120),Z3833⟩,⟨⟨(R Z643 u5 5),Z6753,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1534,(R u57 Z2947 57),(R Z4356 u120 120)⟩,⟨⟨(R u82 Z913 82),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u82 Z913 82),(R u82 Z913 82)⟩,(R u104 (R u100 Z1845 100) 104),Z3252,(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1180,Z7350,Z1180,Z1180⟩,Z2541,Z3635⟩,⟨⟨(R u65 Z434 65),Z6517,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1384 91),Z7738,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2776 u38 38),Z3881⟩,⟨⟨Z677,(R Z6782 u80 80),Z677,Z677⟩,(R u27 Z1558 27),(R u121 Z2982 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7019 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z3318,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6074 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,(R Z7432 u80 80),Z1210,Z1210⟩,(R u82 Z2587 82),Z3712⟩,⟨⟨Z501,(R (R (R Z6636 u44 44) u108 108) u111 111),Z501,Z501⟩,⟨(R u91 Z1421 91),(R Z7793 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2845,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z718 u80 80),Z6835,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1621,(R Z3102 u108 108),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1014,Z7124,Z1014,Z1014⟩,Z2117,Z3376,Z5003⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6165 u128 128),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R (R Z7473 u44 44) u80 80) u108 108) u128 128),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2648,Z3789⟩,⟨⟨Z565,(R Z6698 u128 128),Z565,Z565⟩,Z1496,(R u57 Z2927 57),Z4146⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6879,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u101 (R u65 Z1698 65) 101),Z3158,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u37 Z2287 37),Z3447,(R Z5309 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5744,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1138 82),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2404 u48 48),Z3570⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z6333 u80 80),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1351 82),(R (R Z7698 u44 44) u108 108),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u37 Z2714 37),Z3854⟩,⟨⟨Z656,Z6762,Z656,Z656⟩,Z1539,(R u57 Z2953 57),Z4676⟩,⟨⟨(R u82 Z920 82),(R (R Z6975 u44 44) u108 108),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u104 (R u100 Z1856 100) 104),(R (R Z3262 u111 111) u128 128),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5962,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R (R (R Z7378 u44 44) u108 108) u111 111),Z1184,Z1184⟩,(R Z2563 u18 18),Z3644⟩,⟨⟨Z459,Z6524,Z459,Z459⟩,⟨(R u91 Z1389 91),(R (R Z7752 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2788,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z685,(R Z6789 u80 80),Z685,Z685⟩,(R u91 Z1584 91),(R u57 (R u27 Z3015 27) 57),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z971 91),(R Z7035 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1972 37),Z3326,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6094,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1225 u8 8),(R Z7442 u80 80),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2616,Z3737⟩,⟨⟨Z509,(R (R Z6640 u44 44) u108 108),Z509,Z509⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7826 u44 44) u108 108) u111 111) u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2857 u103 103) u120 120),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨Z727,(R (R Z6849 u44 44) u108 108),Z727,Z727⟩,Z1628,(R u57 Z3118 57),(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨Z1021,(R (R (R Z7153 u44 44) u108 108) u111 111),Z1021,Z1021⟩,(R u110 Z2150 110),Z3384,Z5044⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6217,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7485 u80 80) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2654,Z3811⟩,⟨⟨(R Z588 u44 44),(R (R Z6724 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1504,(R u121 Z2932 121),Z4178⟩,⟨⟨(R Z798 u8 8),(R Z6883 u128 128),(R Z798 u8 8),(R Z798 u8 8)⟩,(R (R Z1734 u36 36) u38 38),(R Z3182 u46 46),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R Z7231 u44 44) u108 108),Z1095,Z1095⟩,(R u110 (R u101 Z2307 101) 110),Z3472,(R Z5369 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5409,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1104 21),Z7246,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u112 (R u110 Z2358 110) 112),Z3519⟩,⟨⟨Z247,(R (R Z6267 u44 44) u108 108),Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7645 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2665,Z3820⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6741 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1524,(R u121 Z2939 121),Z4292⟩,⟨⟨Z830,Z6913,Z830,Z830⟩,(R Z1763 u102 102),Z3202,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5857 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R Z7303 u80 80),Z1148,Z1148⟩,(R u121 Z2516 121),Z3603⟩,⟨⟨Z343,(R (R Z6348 u80 80) u128 128),Z343,Z343⟩,⟨(R u27 Z1377 27),(R (R Z7716 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2734 101),Z3868⟩,⟨⟨Z669,(R (R Z6772 u44 44) u108 108),Z669,Z669⟩,Z1545,(R u121 Z2974 121),Z4724⟩,⟨⟨(R u82 Z927 82),(R (R Z6994 u44 44) u108 108),(R u82 Z927 82),(R u82 Z927 82)⟩,(R u37 Z1885 37),Z3271,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6014,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1197 u85 85),(R Z7394 u128 128),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2578,Z3661⟩,⟨⟨Z478,(R (R Z6542 u44 44) u108 108),Z478,Z478⟩,⟨(R u27 Z1395 27),(R (R (R Z7777 u44 44) u108 108) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2805 u102 102) u120 120),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u110 Z704 110),(R Z6824 u111 111),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u91 Z1592 91),Z3052,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z985,(R Z7071 u80 80),Z985,Z985⟩,(R u57 Z2074 57),Z3351,Z4926⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6112 u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1232,(R (R (R Z7454 u44 44) u80 80) u108 108),Z1232,Z1232⟩,Z2632,Z3756⟩,⟨⟨(R u91 Z541 91),(R (R Z6645 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R (R (R Z7831 u44 44) u108 108) u128 128),Z1447,Z1447⟩,Z2866,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z739,(R (R Z6865 u44 44) u108 108),Z739,Z739⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z3137 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u82 Z1030 82),Z7167,(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2163,Z3413,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1111,(R Z7256 u128 128),Z1111,Z1111⟩,(R u112 (R u110 Z2368 110) 112),Z3545⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z6307 u80 80),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1330,(R (R Z7670 u44 44) u108 108),Z1330,Z1330⟩,(R u100 Z2687 100),Z3824⟩,⟨⟨(R Z639 u5 5),Z6748,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1531,(R u121 Z2943 121),Z4322⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z6931 u128 128),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1789 u36 36),Z3219,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5869 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1160 21),Z7344,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u121 Z2529 121),Z3620⟩,⟨⟨(R Z352 u103 103),(R (R Z6468 u44 44) u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1381 91),Z7728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2753,Z3876⟩,⟨⟨Z673,Z6777,Z673,Z673⟩,Z1551,(R u121 Z2979 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u82 Z933 82),Z7005,(R u82 Z933 82),(R u82 Z933 82)⟩,(R u101 Z1901 101),Z3279,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6028 u128 128),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1202,(R (R (R Z7427 u44 44) u80 80) u108 108),Z1202,Z1202⟩,(R u82 Z2583 82),Z3668⟩,⟨⟨Z491,(R (R Z6573 u44 44) u108 108),Z491,Z491⟩,⟨(R u27 Z1400 27),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2827,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u110 Z715 110),Z6830,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1606,(R (R Z3099 u108 108) u128 128),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1008,(R Z7079 u80 80),Z1008,Z1008⟩,(R u121 Z2102 121),Z3372,(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6143 u44 44) u108 108),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z7470 u44 44) u80 80) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2645,Z3784⟩,⟨⟨(R u91 Z554 91),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,(R Z7851 u128 128),Z1483,Z1483⟩,Z2874,Z4128⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6875 u111 111),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z3144 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1040,(R Z7191 u80 80),Z1040,Z1040⟩,(R (R Z2219 u108 108) u111 111),Z3443,(R Z5134 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5573 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1134 82),(R (R Z7274 u44 44) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2394,Z3564⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z6322 u44 44) u80 80) u108 108),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1346,(R (R Z7690 u44 44) u108 108),Z1346,Z1346⟩,Z2700,Z3835⟩,⟨⟨(R Z644 u5 5),(R (R Z6757 u44 44) u108 108),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1535,(R u57 Z2949 57),(R Z4540 u120 120)⟩,⟨⟨(R u82 Z914 82),(R Z6942 u80 80),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u104 (R u100 Z1850 100) 104),(R (R Z3258 u111 111) u128 128),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5918,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z7351,Z1181,Z1181⟩,Z2547,Z3639⟩,⟨⟨(R u65 Z437 65),Z6518,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z7749 u44 44) u108 108) u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2777 u38 38),Z3882⟩,⟨⟨Z679,(R Z6783 u80 80),Z679,Z679⟩,(R u27 Z1566 27),(R u57 (R u27 Z3003 27) 57),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R Z7020 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1969 37),Z3320,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6076 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1219,(R (R (R Z7437 u44 44) u80 80) u108 108),Z1219,Z1219⟩,Z2588,Z3713⟩,⟨⟨Z506,(R (R Z6637 u44 44) u108 108),Z506,Z506⟩,⟨(R u91 Z1423 91),(R (R (R Z7823 u44 44) u108 108) u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z724,Z6837,Z724,Z724⟩,Z1622,(R (R Z3103 u108 108) u128 128),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u82 Z1016 82),(R (R Z7130 u44 44) u108 108),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2126,Z3378,(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z6205 u44 44) u108 108),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1254,(R (R Z7479 u80 80) u111 111),Z1254,Z1254⟩,Z2649,Z3792⟩,⟨⟨Z570,(R Z6700 u128 128),Z570,Z570⟩,(R Z1498 u85 85),(R u57 Z2929 57),Z4156⟩,⟨⟨Z780,(R Z6880 u128 128),Z780,Z780⟩,(R u101 (R u65 Z1703 65) 101),Z3173,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z7198 u80 80),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u37 Z2290 37),Z3456,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5747 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1139 82),(R Z7283 u111 111),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R Z2406 u48 48),Z3572⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z6334 u80 80),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1353 82),Z7701,(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u37 (R u21 Z2716 21) 37),Z3859⟩,⟨⟨Z660,(R Z6763 u128 128),Z660,Z660⟩,Z1540,(R u57 Z2954 57),Z4684⟩,⟨⟨(R u82 Z921 82),Z6979,(R u82 Z921 82),(R u82 Z921 82)⟩,(R u104 (R u100 Z1857 100) 104),Z3265,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5988,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R (R Z7379 u44 44) u108 108),Z1193,Z1193⟩,Z2568,Z3645⟩,⟨⟨Z463,Z6525,Z463,Z463⟩,⟨(R u91 Z1390 91),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2800 u102 102) u120 120),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z688,(R Z6790 u80 80),Z688,Z688⟩,(R u91 Z1585 91),(R u121 (R u91 Z3029 91) 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z7036 u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1973 37),Z3327,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1226 u8 8),(R Z7444 u80 80),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2618,Z3750⟩,⟨⟨Z510,(R (R Z6641 u44 44) u108 108),Z510,Z510⟩,⟨(R u91 Z1427 91),(R (R Z7827 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2860,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z728,(R Z6851 u111 111),Z728,Z728⟩,Z1631,(R u57 Z3123 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u82 Z1026 82),(R (R Z7154 u44 44) u108 108),(R u82 Z1026 82),(R u82 Z1026 82)⟩,Z2152,Z3385,(R Z5047 u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6219,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7486 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2656,Z3813⟩,⟨⟨Z593,(R Z6730 u128 128),Z593,Z593⟩,Z1507,(R u121 Z2933 121),Z4182⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z6894 u44 44) u108 108),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R (R Z1735 u36 36) u38 38),(R u110 Z3192 110),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨(R u21 Z1097 21),Z7235,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u110 (R u101 Z2310 101) 110),Z3508,Z5403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5412 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1105 21),Z7248,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 (R u110 Z2359 110) 112),Z3521⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6268 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R (R Z7653 u44 44) u108 108),Z1307,Z1307⟩,(R Z2670 u36 36),Z3821⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6743 u111 111),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1525,(R u121 Z2940 121),Z4296⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6916 u128 128),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1765,(R u110 Z3203 110),(R (R (R Z4822 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1151 21),(R Z7304 u80 80),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u121 Z2519 121),Z3613⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6457,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1378 91),(R (R (R Z7717 u44 44) u108 108) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2738 101),Z3873⟩,⟨⟨Z670,(R Z6774 u111 111),Z670,Z670⟩,Z1546,(R u121 Z2975 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u82 Z930 82),Z6999,(R u82 Z930 82),(R u82 Z930 82)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3273,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u85 85),(R Z7396 u128 128),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2579,Z3663⟩,⟨⟨Z480,(R (R Z6544 u44 44) u108 108),Z480,Z480⟩,⟨(R u27 Z1397 27),(R (R Z7778 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2806,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u110 Z706 110),Z6825,(R u110 Z706 110),(R u110 Z706 110)⟩,(R u91 Z1596 91),Z3074,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z989,(R Z7072 u80 80),Z989,Z989⟩,(R u121 Z2093 121),Z3352,Z4947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6125,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1238,(R Z7457 u80 80),Z1238,Z1238⟩,Z2641,Z3763⟩,⟨⟨(R u91 Z544 91),(R (R Z6646 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1455 21),(R (R (R Z7832 u44 44) u108 108) u128 128),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2868,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z761,(R (R Z6866 u44 44) u108 108),Z761,Z761⟩,(R (R Z1656 u80 80) u128 128),(R u121 Z3138 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u82 Z1031 82),(R (R Z7181 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R Z2167 u108 108),Z3415,(R Z5098 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5450 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R (R Z7258 u44 44) u108 108),Z1115,Z1115⟩,(R u112 (R u110 Z2371 110) 112),Z3546⟩,⟨⟨(R Z294 u72 72),(R Z6313 u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1331 u18 18),(R (R Z7671 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,Z2688,Z3825⟩,⟨⟨(R Z640 u5 5),(R Z6749 u80 80),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1532,(R u121 Z2944 121),Z4328⟩,⟨⟨(R u82 Z910 82),(R Z6934 u80 80),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u100 Z1801 100),Z3233,(R (R (R Z4834 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5870 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1164 21),(R (R Z7346 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u121 Z2532 121),Z3632⟩,⟨⟨Z406,(R (R Z6505 u44 44) u108 108),Z406,Z406⟩,⟨(R u91 Z1382 91),(R (R Z7734 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2764,Z3877⟩,⟨⟨Z674,(R Z6778 u128 128),Z674,Z674⟩,Z1552,(R u121 Z2980 121),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u82 Z934 82),(R (R (R Z7017 u44 44) u108 108) u111 111),(R u82 Z934 82),(R u82 Z934 82)⟩,(R u101 Z1902 101),Z3282,(R (R (R Z4894 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,Z6062,Z88,Z88⟩,⟨Z1206,(R (R Z7429 u80 80) u111 111),Z1206,Z1206⟩,(R u82 Z2585 82),Z3670⟩,⟨⟨Z497,(R (R Z6575 u44 44) u108 108),Z497,Z497⟩,⟨(R u27 Z1402 27),(R Z7789 u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2829,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u110 Z716 110),(R (R Z6832 u44 44) u108 108),(R u110 Z716 110),(R u110 Z716 110)⟩,Z1614,(R Z3100 u128 128),(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z1011 u18 18),(R (R Z7111 u44 44) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u121 Z2106 121),Z3373,Z4980⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6144 u44 44) u108 108),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z7471 u44 44) u80 80) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2646,Z3786⟩,⟨⟨(R u91 Z555 91),(R Z6673 u111 111),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1494 u85 85),(R Z7852 u128 128),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2877,Z4136⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6876 u111 111),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3149 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),(R Z7192 u80 80),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2221 u108 108) u111 111),Z3445,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5599,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R (R Z7275 u44 44) u108 108),Z1136,Z1136⟩,Z2395,Z3566⟩,⟨⟨Z300,(R (R (R Z6324 u44 44) u80 80) u108 108),Z300,Z300⟩,⟨(R u82 Z1347 82),Z7693,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u37 Z2703 37),Z3837⟩,⟨⟨Z645,(R Z6759 u111 111),Z645,Z645⟩,Z1537,(R u57 Z2950 57),Z4544⟩,⟨⟨(R u82 Z916 82),(R Z6944 u80 80),(R u82 Z916 82),(R u82 Z916 82)⟩,(R u104 (R u100 Z1851 100) 104),(R Z3259 u128 128),(R (R (R Z4845 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5938,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R (R Z7355 u44 44) u108 108),Z1182,Z1182⟩,Z2553,Z3641⟩,⟨⟨(R u65 Z441 65),Z6519,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),(R (R Z7750 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2778 u38 38),Z3883⟩,⟨⟨Z682,(R Z6784 u80 80),Z682,Z682⟩,(R u27 Z1570 27),(R u57 (R u27 Z3012 27) 57),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1970 37),Z3321,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6086,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1222 u8 8),(R Z7440 u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2594,Z3718⟩,⟨⟨Z507,(R (R Z6638 u44 44) u108 108),Z507,Z507⟩,⟨(R u91 Z1424 91),(R (R (R Z7824 u44 44) u108 108) u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z725,(R (R Z6841 u44 44) u108 108),Z725,Z725⟩,Z1623,(R u57 Z3106 57),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u82 Z1018 82),(R Z7136 u128 128),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R Z2140 u44 44) u46 46),Z3380,Z5042⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z6206 u44 44) u108 108),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7483 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2651,Z3799⟩,⟨⟨Z576,(R Z6712 u128 128),Z576,Z576⟩,(R Z1499 u85 85),(R u121 Z2930 121),Z4172⟩,⟨⟨Z783,Z6881,Z783,Z783⟩,(R u101 (R u65 Z1704 65) 101),(R Z3179 u46 46),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z7199 u80 80),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u37 Z2291 37),Z3469,(R Z5336 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1140 82),Z7288,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R Z2407 u48 48),Z3579⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6335 u80 80),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1356,(R (R (R Z7713 u44 44) u108 108) u111 111),Z1356,Z1356⟩,(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨⟨Z665,Z6767,Z665,Z665⟩,Z1541,(R u57 Z2955 57),Z4700⟩,⟨⟨(R u82 Z922 82),(R (R Z6985 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u104 (R u100 Z1863 100) 104),Z3266,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1194,(R (R Z7380 u44 44) u108 108),Z1194,Z1194⟩,(R u82 Z2571 82),Z3647⟩,⟨⟨Z471,Z6526,Z471,Z471⟩,⟨(R u91 Z1391 91),(R Z7765 u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2802 u102 102) u120 120),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z694 u46 46),(R (R Z6792 u80 80) u128 128),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u91 Z1586 91),(R u121 (R u91 Z3038 91) 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7046 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1974 37),Z3328,Z4904⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6098 u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2621,Z3752⟩,⟨⟨Z511,(R (R Z6642 u44 44) u108 108),Z511,Z511⟩,⟨(R u91 Z1428 91),(R (R Z7828 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2861,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z729,Z6852,Z729,Z729⟩,Z1634,(R u57 Z3124 57),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u82 Z1027 82),(R (R Z7155 u44 44) u108 108),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u110 Z2160 110),Z3386,Z5048⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6234 u80 80),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7487 u80 80) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2658,Z3814⟩,⟨⟨Z605,Z6732,Z605,Z605⟩,Z1509,(R u121 Z2934 121),Z4194⟩,⟨⟨(R Z800 u48 48),(R Z6900 u128 128),(R Z800 u48 48),(R Z800 u48 48)⟩,(R Z1737 u38 38),Z3193,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),(R (R Z7241 u44 44) u108 108),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u110 (R u101 Z2311 101) 110),Z3509,(R Z5404 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21292 ok21292)
