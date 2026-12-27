import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 116560715481146) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 103363488743436) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 129757271130206) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3211649) (lf 1155085) (lf 1155085)) (node (lf 169332575764533) (lf 1080969474288910366) (lf 169332575764533) (lf 169332575764533)) (node (lf 12544308438262509879364) (lf 120955809267726) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852564565)) (node (node (lf 120409073901723) (lf 878307492533633076) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311917) (lf 1080987070233313366) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 122057602613296) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 53328528793625) (lf 1144039662764933220) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744817) (lf 7305703361494888349704) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 96767761055776) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 8117414146134136815628) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 8781641067768174051376) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113260302033030) (lf 1966091) (lf 113260302033030) (lf 113260302033030)) (node (lf 104465954029718) (lf 9150620980841263448104) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967038151) (lf 9445615749340171108366) (lf 14967038151) (lf 14967038151)) (lf 17249018041)) (node (node (lf 51131384569869) (lf 1144021520219095098) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 5903588682303826657288) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344028) (lf 140750642741316) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1148555359906676926)) (node (node (lf 123708011454617) (lf 102265050841116) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 9445624753240890982408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134156258156770) (lf 8707709967489032486944) (lf 134156258156770) (lf 134156258156770)) (lf 3490079))) (node (node (node (lf 1543626759) (lf 3260781) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 139653010145376) (lf 131403519221903) (lf 131403519221903)) (node (lf 647183) (lf 8707863078881247084556) (lf 647183) (lf 647183)) (node (lf 9372026984762366017742) (lf 9445624786226239815748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 878288799225069596) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1080966177230372916) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 1261594) (lf 15101239449) (lf 15101239449)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 84671522357256) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 8707583863400931000346) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969585)) (node (node (lf 11745435815) (lf 138549069316126) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 8190993956846249820172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071983720075411622) (lf 8781650066171335786528) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375413))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474381430824) (lf 8486258964412544385052) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184724396556360) (lf 7231817309306648477710) (lf 184724396556360) (lf 184724396556360)) (node (lf 1007699) (lf 8781713137456840015942) (lf 1007699) (lf 1007699))) (node (node (lf 10268893321) (lf 954870334661230632) (lf 10268893321) (lf 10268893321)) (node (lf 12819325083) (lf 1117024661869101120) (lf 12819325083) (lf 12819325083)) (node (lf 6241869851) (lf 122056528871456) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 122606352326799) (lf 1008923977362178134) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222010401) (lf 87970057289736) (lf 35738222010401) (lf 35738222010401)) (node (lf 70925010329633) (lf 7231970438291049119770) (lf 70925010329633) (lf 70925010329633)) (lf 9482761497348356702400)) (node (node (lf 101166882300070) (lf 117659287601196) (lf 101166882300070) (lf 101166882300070)) (node (lf 7896134315035445444742) (lf 84671790792716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 130854501072956) (lf 8255283307) (lf 8255283307)) (lf 3375425)))) (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 1351139265865973805) (lf 136351925076026) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 647235) (lf 122055186694156) (lf 647235) (lf 647235)) (node (lf 1639378441399468076) (lf 140753327095916) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9887652997285959254020) (lf 13087522846) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16376070325) (lf 8264916056523206393896) (lf 16376070325) (lf 16376070325)) (node (lf 121510330785989) (lf 140747018862606) (lf 121510330785989) (lf 121510330785989)) (lf 16712114389)) (node (node (lf 981886983818403986) (lf 1008913530995081268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899919622172) (lf 1117024664016584800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492374438441861204) (lf 107764756545596) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14093889002893577404478)) (node (node (lf 10625612834976808796184) (lf 1144040762276560998) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197728441) (lf 8781442887394336833544) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369789603) (lf 120957017227296) (lf 15369789603) (lf 15369789603)) (lf 3244303))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 125358553464916) (lf 61027123585039) (lf 61027123585039)) (node (lf 1053962173398220994) (lf 8191237151226128269324) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438324271) (lf 9445804919216218685488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 8781541969884674048014) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 121506840682651) (lf 963877535526600768) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401697948) (lf 8117197971152999383048) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1826911) (lf 130855172161606) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 680003) (lf 9445723832432693313544) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8191237162221244547104) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 16040583343) (lf 16108011622) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1163278) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 9445723865418042146884) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642887) (lf 131954482839580) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 8412616116499787612212) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 108861986488346) (lf 16711950537) (lf 16711950537)) (lf 70926889492573)) (node (node (lf 52229017165839) (lf 131954818703432) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 103363220307976) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 108861986488346) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751857)) (node (node (lf 15503515811) (lf 102265856147496) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 84671790792716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016393) (lf 107763951239216) (lf 8121016393) (lf 8121016393)) (lf 3359031))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 132503030849705) (lf 8412670146501176623132) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 6936696425724523053070) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8781650099156684619868) (lf 2007251) (lf 2007251))) (node (node (lf 12416393353) (lf 131954482937896) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 8486529204579442917448) (lf 1548349) (lf 1548349)) (node (lf 14967087323) (lf 1540156) (lf 14967087323) (lf 14967087323)) (lf 141304224719069)) (node (node (lf 122606218076303) (lf 1135024766928781398) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862534705) (lf 8191075019440519381000) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838113) (lf 8117450182627737239578) (lf 8657838113) (lf 8657838113)) (lf 3318163)) (node (node (lf 101166882300040) (lf 16107536428) (lf 101166882300040) (lf 101166882300040)) (node (lf 1646665) (lf 8191048000041778364428) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 129755526299716) (lf 16040960235) (lf 16040960235)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 16107700288) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 7231916387398939181068) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 8117450194722365145136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112161730035853) (lf 13087752250) (lf 112161730035853) (lf 112161730035853)) (node (lf 516119) (lf 8412616109902717845544) (lf 516119) (lf 516119)) (node (lf 134705007206597) (lf 7305757407988951777294) (lf 134705007206597) (lf 134705007206597)) (lf 16980549813)) (node (node (lf 33537319477275) (lf 1135014320561684532) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187741) (lf 9150621013826612281444) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441811996) (lf 129754989428796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358887615)) (node (node (lf 10625756967207516209176) (lf 1135043458626453624) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115288670369) (lf 8781496930589865377800) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 140748226822176) (lf 1876069) (lf 1876069)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (node (lf 15906611405) (lf 8191246158425383026700) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538449985582) (lf 8117459208518689669180) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 115459056910483) (lf 878307490654584856) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120705081) (lf 9298023798844391161900) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 8781641049076476379150) (lf 15101255881) (lf 15101255881)) (lf 17114833147)) (node (node (lf 103914654638221) (lf 131954483134528) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592315) (lf 78074452492296) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701855) (lf 130856648556636) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 159435763007523) (lf 138548935098396) (lf 159435763007523) (lf 159435763007523)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8191246169420499304480) (lf 6912794663) (lf 6912794663)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 17047617662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 108861181181966) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 9445804930211334963268) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 900827138461597726) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638710399003) (lf 9298023806540972556346) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867253227720) (lf 130852219371546) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 68726792364093)) (node (node (lf 86441664369572614550798358) (lf 1144024269602144328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 122054918258696) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 130852219371546) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956250849)) (node (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 103363488743436) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 129754184122416) (lf 8120999977) (lf 8120999977)) (lf 3522871))) (node (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607917) (lf 9150611967044938924060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 8191075022739054264334) (lf 14698586323) (lf 14698586323)) (lf 137455329886418)) (node (node (lf 32437673631771) (lf 131954482970668) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 1117024662405972040) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070931) (lf 1818718) (lf 14967070931) (lf 14967070931)) (lf 141304224522429)) (node (node (lf 8191075032088930599054) (lf 131956428505155) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788228421268288241696) (lf 96766150443016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123710025212065) (lf 8117459189826991996954) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 12550774947) (lf 109962840309806) (lf 12550774947) (lf 12550774947)) (node (lf 598087) (lf 6936696424625011425292) (lf 598087) (lf 598087)) (node (lf 16040943843) (lf 122059079008326) (lf 16040943843) (lf 16040943843)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 117661166649416) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 8707655913298387664908) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167116) (lf 8191246178216592326704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593105863866925062) (lf 14362894422) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 1080987067146305576) (lf 1515671) (lf 1515671)) (node (lf 1540282755446358038) (lf 7305793436785970806798) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 9298276040562678857908)) (node (node (lf 51131384569883) (lf 963877535123947578) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 1144052859924365436) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218709) (lf 120959433146436) (lf 139103322218709) (lf 139103322218709)) (lf 1153061709118554334)) (node (node (lf 106113677910169) (lf 16107372568) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 8117459179931387346952) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852564549) (lf 8781442900588476366880) (lf 7852564549) (lf 7852564549)) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3539307) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 125359358771296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 8191345237617185357836) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 8781641074365243818044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 1026927927625547800) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9372062976718496792620) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 9445732842930482954254) (lf 14430052505) (lf 14430052505)) (lf 17114816747)) (node (node (lf 846764701413228684) (lf 954873085252239432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 7305550239107557474312) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 130857722298476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14167680482238421270592)) (node (node (lf 3154452519) (lf 117658348077086) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910847266882) (lf 6936615359831718608908) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 130857387704518) (lf 8191345248612301635616) (lf 130857387704518) (lf 130857387704518)) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 1080987066072563736) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 130851414065166) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731837104) (lf 9445723866517553774662) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10330428900450345598984) (lf 131954482855966) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1414197357230645274) (lf 8412616123096857378880) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 1117015867253129368) (lf 103364830920736) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 114852675792886373586534460)) (node (node (lf 122606352326811) (lf 1035944475614822484) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 84671522357256) (lf 1581121) (lf 1581121)) (node (lf 70925010329693) (lf 8117360110635189665818) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171700928)) (node (node (lf 3825541129) (lf 102266124582956) (lf 3825541129) (lf 3825541129)) (node (lf 98531217785703672605851654) (lf 122055186694156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396739112) (lf 108864268189756) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3506491))) (node (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564880044) (lf 1144046257217454108) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8043744303020015894674) (lf 96766553096206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061)) (node (node (lf 87421711769747) (lf 1008913530592428078) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221977645) (lf 1080987070099095636) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846119067) (lf 103365904662576) (lf 16846119067) (lf 16846119067)) (lf 139104127525053)) (node (node (lf 8191210140077751713934) (lf 1035953271707844708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 120955406614536) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821469) (lf 8191345245313766752282) (lf 17248821469) (lf 17248821469)) (lf 3178765)) (node (node (lf 128655344124076) (lf 105565196386356) (lf 128655344124076) (lf 128655344124076)) (node (lf 4899512329) (lf 8191075021639542636556) (lf 4899512329) (lf 4899512329)) (node (lf 2056427) (lf 122060555403356) (lf 2056427) (lf 2056427)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 59927477755949) (lf 123157785346106) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512009) (lf 107761535320076) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399517284) (lf 130856782774366) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094170578948) (lf 3309953) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12617973941) (lf 1080973872335487006) (lf 12617973941) (lf 12617973941)) (node (lf 1531287651155091538) (lf 122055320911886) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 7852433461)) (node (node (lf 837756402579759250) (lf 900827139937992756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810925) (lf 1144046261109768278) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555767837) (lf 129754184122416) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 53328528777241) (lf 131956831969382) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 8117360100739585015816) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 103364830920736) (lf 6913040483) (lf 6913040483)) (lf 3326221))) (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 61026184060967) (lf 138551887888456) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794243) (lf 8781496932788888633356) (lf 1794243) (lf 1794243)) (node (lf 9298240007367613317292) (lf 8707863098672456384560) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113261375774854) (lf 1966147) (lf 113261375774854) (lf 113261375774854)) (node (lf 1515577) (lf 1117024660258488360) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 8117459183229922230286) (lf 14967038103) (lf 14967038103)) (lf 140754200461496)) (node (node (lf 10478164998020239958042) (lf 900825483422752832) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100905906333) (lf 76974940848136) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811278492) (lf 120959567364166) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2105473)) (node (node (lf 864779649745649816) (lf 105563585773596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602263833815416992) (lf 8191345235418162102280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741859012) (lf 8781496943784004911136) (lf 129757741859012) (lf 129757741859012)) (lf 3211553))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 16107995236) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 8191345268403510935620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 878300893853155356) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 9297996781644673400884) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 96767358402586) (lf 16711852233) (lf 16711852233)) (lf 2072701)) (node (node (lf 18144022454287) (lf 1026930679290298440) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 87970057289736) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612375) (lf 96767358402586) (lf 140202699612375) (lf 140202699612375)) (lf 141304358969537)) (node (node (lf 11342766215) (lf 139648580960286) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 8707502790911056789516) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016421) (lf 9445732852826087604256) (lf 8121016421) (lf 8121016421)) (lf 3391797))) (node (node (node (lf 9740205152083657170950) (lf 3506553) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381414440) (lf 9150341751067296202780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549217352) (lf 7305604285601620901902) (lf 22549217352) (lf 22549217352)) (node (lf 1666398940121808978) (lf 9445795924111591833670) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 101715631349897) (lf 1008913530189774888) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845889723) (lf 1135039060378615872) (lf 16845889723) (lf 16845889723)) (node (lf 6376087635) (lf 129753110380576) (lf 6376087635) (lf 6376087635)) (lf 139105067180221)) (node (node (lf 122608365609119) (lf 1026938375871692886) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221944865) (lf 6493974564656153624584) (lf 35738221944865) (lf 35738221944865)) (node (lf 8657838173) (lf 8707709964190497603610) (lf 8657838173) (lf 8657838173)) (lf 3162371)) (node (node (lf 96768366002312) (lf 123156845821996) (lf 96768366002312) (lf 96768366002312)) (node (lf 8486430125394151096454) (lf 6493947545257412608012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 108864805060676) (lf 7449960547) (lf 7449960547)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 129751768203276) (lf 745551) (lf 745551)) (node (lf 132507057873125) (lf 140753461313646) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 94568470126724) (lf 13087604776) (lf 94568470126724) (lf 94568470126724)) (node (lf 16376103093) (lf 1080958479843557416) (lf 16376103093) (lf 16376103093)) (node (lf 14832804037) (lf 7305703364793423233038) (lf 14832804037) (lf 14832804037)) (lf 16712114357)) (node (node (lf 981886983952621714) (lf 1026927929504596020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714830349899516968988) (lf 1135039062526099552) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12839366271999406669852) (lf 108864268189756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14093889002893577273406)) (node (node (lf 10625756950164884652056) (lf 136355549569144) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 7231970428395444469768) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 122056528871456) (lf 15772475619) (lf 15772475619)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567662002214) (lf 16107864148) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832738501) (lf 8781532961585907662860) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 7305793462074738245692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1234031379621265427) (lf 17047249022) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 9445624756539425865742) (lf 14430150857) (lf 14430150857)) (lf 8523833435)) (node (node (lf 103914386186381) (lf 1008913531800387648) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 8190984947447971807240) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690034719) (lf 140750776959046) (lf 53332690034719) (lf 53332690034719)) (lf 70927023808609)) (node (node (lf 1008911880453079192) (lf 125354795368476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 811075) (lf 8707863076682223829000) (lf 811075) (lf 811075)) (node (lf 7449927779) (lf 8781532972581023940640) (lf 7449927779) (lf 7449927779)) (lf 3359011))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 138553901154406) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 96766553096206) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 8707863109667572662340) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 1144021518205829148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1135039059573309492) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 120956614574106) (lf 15101141145) (lf 15101141145)) (lf 70926889492541)) (node (node (lf 17044242358287) (lf 1117002671837872200) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114341567) (lf 107761266884616) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 120956614574106) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751809)) (node (node (lf 15503581351) (lf 109962437656616) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 87970325725196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 108863462883376) (lf 8121016361) (lf 8121016361)) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 7231844330904412749838) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 9445732885811436437596) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278472) (lf 1116999921246863400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026805) (lf 1080989268317077576) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853203) (lf 1605700) (lf 14832853203) (lf 14832853203)) (lf 141304224719037)) (node (node (lf 122606218043535) (lf 1144031966183538774) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862534689) (lf 8707583853505326350344) (lf 70922862534689) (lf 70922862534689)) (node (lf 12987084341976450695200) (lf 8191237158922709663770) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3416479)) (node (node (lf 11745468579) (lf 136350985551916) (lf 11745468579) (lf 11745468579)) (node (lf 4899528773) (lf 8707556834106585333772) (lf 4899528773) (lf 4899528773)) (node (lf 15906726115) (lf 130855037943876) (lf 15906726115) (lf 15906726115)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (node (lf 12175328519692063621130) (lf 7305703363693911605260) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057823917) (lf 8191237171017337569328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1396149973103722518) (lf 8486403086197690269736) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1098999269653364932) (lf 8117414147233648443406) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547861)) (node (node (lf 51129505521691) (lf 1144021519816441908) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472891) (lf 1117024664285020260) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766869) (lf 130854501072956) (lf 139103053766869) (lf 139103053766869)) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 1144050657881211000) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695665) (lf 7305793433487435923464) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806341) (lf 7231916398394055458848) (lf 6778806341) (lf 6778806341)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (node (lf 14832738445) (lf 8707754992490189996044) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 8191246184813662093372) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 9371810775139363586092) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 9445723835731228196878) (lf 16711950551) (lf 16711950551)) (lf 16980599019)) (node (node (lf 121506840682637) (lf 1116999922857476160) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 5903597689503081414664) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451359) (lf 140752253354076) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 1368227) (lf 139648446742556) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 5682236762817187397644) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 8707755003485306273824) (lf 131407143526599) (lf 131407143526599)) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3473779) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 120955809267726) (lf 13893165199) (lf 13893165199)) (node (lf 141303419347121) (lf 8191345269503022563398) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261025489527685128) (lf 954870333990141982) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1414164371881811994) (lf 1080973874214535226) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1008923978503880856) (lf 140747824168986) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 114852675792889672658419772)) (node (node (lf 88521357615255) (lf 963886881576763476) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 129751499767816) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 140747824168986) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141303956250817)) (node (node (lf 2751782921) (lf 138549740404776) (lf 2751782921) (lf 2751782921)) (node (lf 56630687899719) (lf 107761535320076) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778593321) (lf 130853695766576) (lf 6778593321) (lf 6778593321)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607913) (lf 9298185919634883772444) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 8707583856803861233678) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 85232590831888008332066826) (lf 1144021519279570988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860085) (lf 1135039060915486792) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846151899) (lf 1933420) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 8191210140627843104918) (lf 131956429316192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268288176160) (lf 103363220307976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 17248821471) (lf 8191246166121964421146) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 15772115117) (lf 125356003328046) (lf 15772115117) (lf 15772115117)) (node (lf 4899528713) (lf 7231844329804901122060) (lf 4899528713) (lf 4899528713)) (node (lf 16846282987) (lf 129755660517446) (lf 16846282987) (lf 16846282987)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 8781442889593360089100) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167084) (lf 8707755012281399296048) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105864873598986) (lf 15033983072) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564839) (lf 8486529186987256873000) (lf 1564839) (lf 1564839)) (node (lf 1540278906820018198) (lf 8117450176030667472910) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2039929)) (node (node (lf 33537319477261) (lf 1008913531397734458) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 5239505895649074839560) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 122058944790596) (lf 139103053717661) (lf 139103053717661)) (lf 1153061709118554302)) (node (node (lf 123708011454623) (lf 92369446043676) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 8191246156226359771144) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681093) (lf 7231970441589584003104) (lf 130307497681093) (lf 130307497681093)) (lf 3162395))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 16107962464) (lf 131403519221927) (lf 131403519221927)) (node (lf 647239) (lf 8707854071681992327180) (lf 647239) (lf 647239)) (node (lf 140203773485287) (lf 8117459212916736180292) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 131954482806808) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 8412616113201252728878) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 8781713106670514438158) (lf 16711868569) (lf 16711868569)) (lf 17114816731)) (node (node (lf 990895282853224602) (lf 963880284506996808) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341791) (lf 8117206978352254140424) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 140753461313646) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14167680481138641207360)) (node (node (lf 6912548903) (lf 123155906297886) (lf 6912548903) (lf 6912548903)) (node (lf 11953868501719538221060) (lf 7231763265011608305676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130857387704486) (lf 8707854082677108604960) (lf 130857387704486) (lf 130857387704486)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1144046256949018648) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770998018190) (lf 140747018862606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541424) (lf 8707863110767084290118) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1261038684137005064) (lf 1144021518340046878) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12819341499) (lf 1080973874617188416) (lf 12819341499) (lf 12819341499)) (node (lf 1117015867118911640) (lf 107762877497376) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 131955624009812) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260913) (lf 7305604282303086018568) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690051105) (lf 8191147086930162090010) (lf 53332690051105) (lf 53332690051105)) (lf 9482770506747171569856)) (node (node (lf 97318121824393) (lf 105564659515436) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 129751768203276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843262521384) (lf 120958896275516) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3522875))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 1080969475564880040) (lf 7379562407478526738462) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1744981) (lf 103363622961166) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 102815008792731) (lf 131954482987054) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 1080989269122383956) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 107763951239216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131228)) (node (node (lf 1318945) (lf 131956697751652) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 122054918258696) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101304993) (lf 8781641055673546145818) (lf 15101304993) (lf 15101304993)) (lf 3195149)) (node (node (lf 128655344107682) (lf 16107601972) (lf 128655344107682) (lf 128655344107682)) (node (lf 4899512329) (lf 8707583855704349605900) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 129757136912476) (lf 1941613) (lf 1941613)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 125356808634426) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 108861046964236) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 140752387571806) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1206988890263601156) (lf 13087473688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134153036562613) (lf 1080987066475216926) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832804051) (lf 129751902421006) (lf 14832804051) (lf 14832804051)) (lf 16980582645)) (node (node (lf 981871590655615122) (lf 954870335466537012) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570810909) (lf 9298185957018279116896) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 130853695766576) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 53330676293661) (lf 1117019164512288870) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 8191147077034557440008) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 107762877497376) (lf 15504023779) (lf 15504023779)) (lf 3162383))) (node (node (node (lf 873787397950718084) (lf 3162463) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 61026184060943) (lf 139651399532616) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 7305793435686459179020) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 8781650074967428808752) (lf 1957999) (lf 1957999))) (node (node (lf 113261375897743) (lf 1966275) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362543157) (lf 1144046258022760488) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 8191246159524894654478) (lf 14430036119) (lf 14430036119)) (lf 2056315)) (node (node (lf 88521223397517) (lf 900827140743299136) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084401006900703232156) (lf 6936606350433440595976) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298154428528259072156) (lf 122059079008326) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841401)) (node (node (lf 1008894837821505688) (lf 109961632350236) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 565315) (lf 8707854069482969071624) (lf 565315) (lf 565315)) (node (lf 134155788370116) (lf 7305793446681575456800) (lf 134155788370116) (lf 134155788370116)) (lf 3277089))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 84671925010446) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 8707854102468317904964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 963877533110681628) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1080969475765305396) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 103364428267546) (lf 14295834777) (lf 14295834777)) (lf 70926889607261)) (node (node (lf 52229017165851) (lf 1035937878545055816) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 1114120) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612319) (lf 103364428267546) (lf 140202699612319) (lf 140202699612319)) (lf 141304358904033)) (node (node (lf 15503532199) (lf 94569274638376) (lf 15503532199) (lf 15503532199)) (node (lf 125908377182341) (lf 8781289767206029213708) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040457) (lf 8781713116566119088160) (lf 6913040457) (lf 6913040457)) (lf 3506485))) (node (node (node (lf 9740205152083657170948) (lf 3539321) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751783085) (lf 8412616103305648078876) (lf 106114751783085) (lf 106114751783085)) (node (lf 22549364814) (lf 87970459942926) (lf 22549364814) (lf 22549364814)) (node (lf 2056437) (lf 9445804931310846591046) (lf 2056437) (lf 2056437))) (node (node (lf 10805780617) (lf 1026927928699289640) (lf 10805780617) (lf 10805780617)) (node (lf 16845856923) (lf 1144046259633373248) (lf 16845856923) (lf 16845856923)) (node (lf 8255168603) (lf 130852622024736) (lf 8255168603) (lf 8255168603)) (lf 139105067049149)) (node (node (lf 87421577519247) (lf 131955758227542) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567473) (lf 7305631303900850290696) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510321697) (lf 8781496940485470027802) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 101166412513416) (lf 125355869110316) (lf 101166412513416) (lf 101166412513416)) (node (lf 8486466154191170060422) (lf 7305604284502109274124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 120959433146436) (lf 8255299691) (lf 8255299691)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 11879686285) (lf 109964048269376) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 130851279847436) (lf 876623) (lf 876623)) (node (lf 139104396091627) (lf 8781496952580097933360) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112160656171140) (lf 13087653934) (lf 112160656171140) (lf 112160656171140)) (node (lf 516153) (lf 8264925063722461151272) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 8191147080333092323342) (lf 16443482325) (lf 16443482325)) (lf 16980549861)) (node (node (lf 1286173) (lf 131954483036212) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 1144046261780856928) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441861148) (lf 120958896275516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358985967)) (node (node (lf 10625756967207516225564) (lf 138554572824700) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728433) (lf 7305757404690416893960) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504007331) (lf 129753110380576) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 136353669906516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 9445615748240659480588) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182222) (lf 8117450201319434911804) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403111059) (lf 878287699444989976) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 8191345238716696985614) (lf 16711868629) (lf 16711868629)) (lf 8523833403)) (node (node (lf 121506572230797) (lf 1026927930309902400) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 8781280757807751200776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701911) (lf 122060555403356) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 1008911880453062808) (lf 16107405340) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 8781650052977196253192) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 9445615759235775758368) (lf 6913024071) (lf 6913024071)) (lf 3440941))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 16644964472) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 103363622961166) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363565) (lf 8781650085962545086532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 878300893987373086) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1144046258828066868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 122056126218266) (lf 16711950489) (lf 16711950489)) (lf 70926889361469)) (node (node (lf 52228882915343) (lf 1135017065582231619) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 108860778528776) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 122056126218266) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224686305)) (node (node (lf 15503515783) (lf 123156577386536) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 1146892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912811049) (lf 120958090969136) (lf 6912811049) (lf 6912811049)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 8486529180390187106332) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839151123) (lf 7305631307199385174030) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 8781713150650979549278) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 9150611991234194735176) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846135515) (lf 1622086) (lf 16846135515) (lf 16846135515)) (lf 141304224653533)) (node (node (lf 122608365592719) (lf 1026943873429831776) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862469153) (lf 8781370829800298774536) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101321437) (lf 8781532969282489057306) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 12550791341) (lf 138550008840236) (lf 12550791341) (lf 12550791341)) (node (lf 4899528773) (lf 87970325725196) (lf 4899528773) (lf 4899528773)) (node (lf 16846266603) (lf 140750642741316) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 15906218125) (lf 138551351017536) (lf 15906218125) (lf 15906218125)) (node (lf 1695949) (lf 8117360102938608271372) (lf 1695949) (lf 1695949)) (node (lf 139104396091565) (lf 8781532981377116962864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 1080973873006575656) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 8191201123528620867598) (lf 1761367) (lf 1761367)) (lf 16443547829)) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 1135043461646352504) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733455517) (lf 140750105870396) (lf 121510733455517) (lf 121510733455517)) (lf 140204578824415)) (node (node (lf 106113677910173) (lf 1144052856904466556) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 8191237149027105013768) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852630117) (lf 8117360113933724549152) (lf 7852630117) (lf 7852630117)) (lf 3424537))) (node (node (node (lf 107761535877253) (lf 3211625) (lf 107761535877253) (lf 107761535877253)) (node (lf 11879702671) (lf 125358687682646) (lf 11879702671) (lf 11879702671)) (node (lf 15906480269) (lf 8781541968785162420236) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 8781541995173441486908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838675991) (lf 954870333587488792) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 8412616112101741101100) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 8707863079980758712334) (lf 15101255833) (lf 15101255833)) (lf 16980599003)) (node (node (lf 121508719763613) (lf 1135014321366990912) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 78074452492296) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 129757271130206) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 1859747) (lf 94568603549726) (lf 1859747) (lf 1859747)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 8781541979780278698016) (lf 127008828350631) (lf 127008828350631)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845519) (lf 122055320911886) (lf 16040845519) (lf 16040845519)) (node (lf 140753663541484) (lf 8707854103567829532742) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1261038684137005078) (lf 1008913529518686238) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1414197357364871227) (lf 1080987068354265146) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1117015867253227672) (lf 1310752) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658288700)) (node (node (lf 88521357615247) (lf 1008922877850550356) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 130851011411976) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 7231916395095520575514) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 31339370061833) (lf 139649252048936) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848834) (lf 108861046964236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120770601) (lf 140749300564016) (lf 8120770601) (lf 8120770601)) (lf 3391803))) (node (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446912544936) (lf 9150620974244193681436) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 8781370833098833657870) (lf 14698602707) (lf 14698602707)) (lf 8389599349)) (node (node (lf 85232590957989897477251082) (lf 878307492130979886) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570860077) (lf 1144046260170244168) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070875) (lf 1949806) (lf 14967070875) (lf 14967070875)) (lf 139104664527037)) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268019740704) (lf 107761266884616) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101321377) (lf 8707755000186771390490) (lf 15101321377) (lf 15101321377)) (lf 3227913)) (node (node (lf 102266259734690) (lf 16107552814) (lf 102266259734690) (lf 102266259734690)) (node (lf 4899528713) (lf 7305631306099873546252) (lf 4899528713) (lf 4899528713)) (node (lf 1958123) (lf 130855172161606) (lf 1958123) (lf 1958123)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 125357748158536) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695939) (lf 7231970430594467725324) (lf 1695939) (lf 1695939)) (node (lf 8855504637150434525356) (lf 8781541988576371720240) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81605370723245044522893318) (lf 15302418532) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564823) (lf 1080989266169593896) (lf 1564823) (lf 1564823)) (node (lf 1540282755446259734) (lf 8191237152325639897102) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1693423836756607032)) (node (node (lf 51129505521677) (lf 131954483085370) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 76974940848136) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811344076) (lf 129755526299716) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153061709118423230)) (node (node (lf 106113677893785) (lf 94568469331996) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545760) (lf 8707754990291166740488) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079493) (lf 7305757417884556427296) (lf 134706081079493) (lf 134706081079493)) (lf 3195163))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 136354475212896) (lf 105015240155279) (lf 105015240155279)) (node (lf 778319) (lf 8781641047976964751372) (lf 778319) (lf 778319)) (node (lf 131407411994799) (lf 8191246189211708604484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 1080987067548958766) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 9445804900524521013262) (lf 15101239497) (lf 15101239497)) (lf 17114816699)) (node (node (lf 990895282651873420) (lf 1008916274136809483) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341883) (lf 8190993954647226564616) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 7231844337501482516506) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002353)) (node (node (lf 6912598055) (lf 16107421726) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 7305550241306580729868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008761233574) (lf 8781641058972081029152) (lf 127008761233574) (lf 127008761233574)) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369121227842879528) (lf 7379454319987958022172) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510207049) (lf 84671925010446) (lf 6510207049) (lf 6510207049)) (node (lf 140753663525040) (lf 8781650087062056714310) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 88520954929289) (lf 878307491728326696) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107355) (lf 1080981571198697536) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 108862389141536) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 1135023667417153620) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862583841) (lf 8117261021547782684680) (lf 70922862583841) (lf 70922862583841)) (node (lf 8657838175) (lf 8707655920994969059354) (lf 8657838175) (lf 8657838175)) (lf 9482770506746634698944)) (node (node (lf 101716705222793) (lf 109962706092076) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023109831) (lf 130851279847436) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 122058407919676) (lf 1925227) (lf 1925227)) (lf 3277117))) (node (node (node (lf 122891) (lf 3506559) (lf 122891) (lf 122891)) (node (lf 1080969475564863656) (lf 7822284265248361283614) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995625029) (lf 107761669537806) (lf 51132995625029) (lf 51132995625029)) (lf 8389566549)) (node (node (lf 120409073885339) (lf 1116999921649516590) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311925) (lf 9298185950421209350228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 108863462883376) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 18144022470681) (lf 1117018065000661092) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744829) (lf 129751499767816) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345474209) (lf 9445723842328297963546) (lf 141302345474209) (lf 141302345474209)) (lf 3244301)) (node (node (lf 128655344124066) (lf 138550545711156) (lf 128655344124066) (lf 128655344124066)) (node (lf 598025) (lf 8781370831999322030092) (lf 598025) (lf 598025)) (node (lf 68726792478821) (lf 130856648556636) (lf 68726792478821) (lf 68726792478821)) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 59927477723149) (lf 16107651130) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514207752328) (lf 120955675049996) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639378441399517228) (lf 130857722298476) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1206988891270258698) (lf 13087506460) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134153036562613) (lf 1144046257351671838) (lf 134153036562613) (lf 134153036562613)) (node (lf 14295916741) (lf 130851414065166) (lf 14295916741) (lf 14295916741)) (lf 16712114405)) (node (node (lf 981886983952629915) (lf 963877534721294388) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570745373) (lf 1080990369439334496) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556701) (lf 140749300564016) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 53330676293657) (lf 1135033563021803622) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171361) (lf 8707655911099364409352) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772459235) (lf 108862389141536) (lf 15772459235) (lf 15772459235)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 123159530176596) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 8117450174931155845132) (lf 1925339) (lf 1925339)) (node (lf 69826438324327) (lf 8781713125362212110384) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 927837191354310790) (lf 16644595832) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825639465) (lf 6862999537914772619308) (lf 3825639465) (lf 3825639465)) (node (lf 999917328870719638) (lf 8707754993589701623822) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849851)) (node (node (lf 103914654638235) (lf 954870336271843392) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697964) (lf 7305541231908302716936) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976408625308) (lf 129755660517446) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841377)) (node (node (lf 8265006124671624773784) (lf 116558702215196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 8781641045777941495816) (lf 581699) (lf 581699)) (node (lf 134156258156740) (lf 8117450185926272122912) (lf 134156258156740) (lf 134156258156740)) (lf 3293473))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 12819226767) (lf 138553766936676) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 87970459942926) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 8781641078763290329156) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 9298023803242437673012) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 107762474844186) (lf 16711852185) (lf 16711852185)) (lf 68727732019293)) (node (node (lf 18144022421519) (lf 131954817695811) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 96766150443016) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 107762474844186) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904001)) (node (node (lf 11745419427) (lf 95668786282536) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 9445372553860781031436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040425) (lf 103365904662576) (lf 6913040425) (lf 6913040425)) (lf 3522869))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751783081) (lf 9150485866255372320796) (lf 106114751783081) (lf 106114751783081)) (node (lf 22549364808) (lf 6493974567954688507918) (lf 22549364808) (lf 22549364808)) (node (lf 2007267) (lf 8707863122861712195676) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 1035935127954047016) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261210) (lf 1080987069293789256) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087579) (lf 1441840) (lf 6376087579) (lf 6376087579)) (lf 141304224719085)) (node (node (lf 105014032031887) (lf 1117010368419266646) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567457) (lf 8117288043145546956808) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010313249) (lf 7305793443383040573466) (lf 70925010313249) (lf 70925010313249)) (lf 3252619)) (node (node (lf 828759099802173576) (lf 126455380754476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 8117261023746805940236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000642732130) (lf 122058944790596) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906250925) (lf 123158187999296) (lf 15906250925) (lf 15906250925)) (node (lf 647179) (lf 140746884644876) (lf 647179) (lf 647179)) (node (lf 139104127639781) (lf 7305793455477668479024) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 112161729912964) (lf 13087703092) (lf 112161729912964) (lf 112161729912964)) (node (lf 466967) (lf 8265006128515753967656) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 7231970431693979353102) (lf 16443416773) (lf 16443416773)) (lf 16980549845)) (node (node (lf 18143888236557) (lf 1116999922052169780) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557187757) (lf 1080990369707769956) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839492372788973043740) (lf 122058407919676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887647)) (node (node (lf 10625756967207516225560) (lf 139654084452478) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728417) (lf 8117414143935113560072) (lf 141300197728417) (lf 141300197728417)) (node (lf 8634112179769926238370) (lf 130852622024736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391763))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 138552693194836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758931085) (lf 8117459182130410602508) (lf 13758931085) (lf 13758931085)) (node (lf 13503516619794991923246) (lf 9445615774628938547260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 878304192119652376) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 9297996777246626889772) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 8707854072781503954958) (lf 14430150809) (lf 14430150809)) (lf 8255266875)) (node (node (lf 121508719730843) (lf 1035935129564659776) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 9445363544462503018504) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 129757136912476) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 9445732839631948070920) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 8117459193125526880288) (lf 7449927751) (lf 7449927751)) (lf 3457325))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 16913399932) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 107761669537806) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 9445732872617296904260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768329) (lf 878307491057238046) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 1080969476167958586) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 129752707727386) (lf 16711753881) (lf 16711753881)) (lf 68727329366109)) (node (node (lf 52228882882575) (lf 1135017070347386952) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 120955406614536) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 129752707727386) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224686273)) (node (node (lf 8486285992611741450374) (lf 16107503656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 96766418878476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121000009) (lf 122057602613296) (lf 8121000009) (lf 8121000009)) (lf 3506487))) (node (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132503030833321) (lf 1080989265364287516) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 8117288046444081840142) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 9445804944504986124382) (lf 1859795) (lf 1859795))) (node (node (lf 17044376608787) (lf 1144021519011135528) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723839311931) (lf 9150620998433449492552) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853147) (lf 1802332) (lf 14832853147) (lf 14832853147)) (lf 141304224653501)) (node (node (lf 7010483411371519295630) (lf 1035951072684589152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96716463925156082222497824) (lf 9445453616455050592264) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141302345490653) (lf 9445615755937240875034) (lf 141302345490653) (lf 141302345490653)) (lf 3547567)) (node (node (lf 15772016813) (lf 139649520484396) (lf 15772016813) (lf 15772016813)) (node (lf 40136939708425) (lf 6493974566855176880140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 120959567364166) (lf 1941739) (lf 1941739)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 139650862661696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 8191147079233580695564) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 8117459201921619902512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593097067773902854) (lf 14228676692) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 9150485872852442087464) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 8781496933888400261134) (lf 52232641372183) (lf 52232641372183)) (lf 16443416757)) (node (node (lf 51129237069837) (lf 900827140340645946) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 1144050660901109880) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053766813) (lf 108864805060676) (lf 139103053766813) (lf 139103053766813)) (lf 140203773386943)) (node (node (lf 123705863954589) (lf 123155503644696) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8781532959386884407304) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693637) (lf 8191147090228696973344) (lf 7315693637) (lf 7315693637)) (lf 3490073))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 9445624755439914237964) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 8707854098070271393852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 1008913529116033048) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 1080987067414741036) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 8781650056275731136526) (lf 16711868617) (lf 16711868617)) (lf 16980598971)) (node (node (lf 121508719730829) (lf 1144021520621748288) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 6493893499862860808200) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 130856782774366) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 1368103) (lf 109961766567966) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 6493893502061884063756) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 9445624766435030515744) (lf 131407143297191) (lf 131407143297191)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 139654889193596) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972559) (lf 129751902421006) (lf 14966972559) (lf 14966972559)) (node (lf 132507124990128) (lf 8781641079862801956934) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1261038683667218440) (lf 1026927928028200990) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104751533025091610) (lf 1135039059975962682) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1117010369560772760) (lf 96767761055776) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 114852675792889672121417788)) (node (node (lf 105014166282395) (lf 1026937276360065108) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 140746616209416) (lf 17114325151) (lf 17114325151)) (node (lf 6510338141) (lf 7305703371390492999706) (lf 6510338141) (lf 6510338141)) (lf 9482770506747171700960)) (node (node (lf 3288670217) (lf 98967589650476) (lf 3288670217) (lf 3288670217)) (node (lf 98530627489893313900199942) (lf 120955675049996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621351947657871400) (lf 107764756545596) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3440955))) (node (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080961229026328744) (lf 1135039057962696732) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569875) (lf 9445453619753585475598) (lf 14698569875) (lf 14698569875)) (lf 8121131093)) (node (node (lf 85232590957988797898440714) (lf 900827139535339566) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 8412724220483030745172) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698569883) (lf 2097280) (lf 14698569883) (lf 14698569883)) (lf 139104664395965)) (node (node (lf 8191210140627843072142) (lf 1144037463741677664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228420168508112928) (lf 108860778528776) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 141302345490593) (lf 9445624763136495632410) (lf 141302345490593) (lf 141302345490593)) (lf 3326217)) (node (node (lf 128654538801314) (lf 102266661453876) (lf 128654538801314) (lf 128654538801314)) (node (lf 598085) (lf 8117288045344570212364) (lf 598085) (lf 598085)) (node (lf 1925347) (lf 140750776959046) (lf 1925347) (lf 1925347)) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025420) (lf 16107765832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794255) (lf 7305757406889440149516) (lf 1794255) (lf 1794255)) (node (lf 9298240007368015970476) (lf 8191345257408394657840) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95668115988614) (lf 15436636262) (lf 95668115988614) (lf 95668115988614)) (node (lf 1368215) (lf 9150611973642008690728) (lf 1368215) (lf 1368215)) (node (lf 14430134471) (lf 8781532962685419290638) (lf 14430134471) (lf 14430134471)) (lf 17249018101)) (node (node (lf 51131384602653) (lf 1116999922454822970) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472877) (lf 5682227753418909384712) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265136760400524181660) (lf 130855037943876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153061708313116862)) (node (node (lf 123708011454621) (lf 98966515908636) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 8781541966586139164680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820260036) (lf 8117414157129253093408) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 138553498501216) (lf 131404458762415) (lf 131404458762415)) (node (lf 909391) (lf 9445723834631716569100) (lf 909391) (lf 909391)) (node (lf 140203773452463) (lf 8781541999571487998020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 7084387492795500675124) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 87971265249306) (lf 16711950549) (lf 16711950549)) (lf 16846119099)) (node (node (lf 990895282853224588) (lf 1008916274136809539) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228243487) (lf 8781289765007005958152) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 7305631313796454940698) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002305)) (node (node (lf 11342766243) (lf 136350046027806) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115941660810297348) (lf 8117206980551277395980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857387475110) (lf 9445723845626832846880) (lf 130857387475110) (lf 130857387475110)) (lf 3326257))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369129474381430828) (lf 8412471988117571960860) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396556360) (lf 6936669404126758780942) (lf 184724396556360) (lf 184724396556360)) (node (lf 1007733) (lf 9445732873716808532038) (lf 1007733) (lf 1007733))) (node (node (lf 10805780631) (lf 900827139132686376) (lf 10805780631) (lf 10805780631)) (node (lf 16845873339) (lf 1080987068756918336) (lf 16845873339) (lf 16845873339)) (node (lf 6376104027) (lf 120957017227296) (lf 6376104027) (lf 6376104027)) (lf 141304224768189)) (node (node (lf 105014166282383) (lf 1144030866671910996) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010417) (lf 8191047997842755108872) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510338081) (lf 8781442897289941483546) (lf 6510338081) (lf 6510338081)) (lf 9482770504547611443392)) (node (node (lf 828759099802173576) (lf 116559775957036) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489772093634) (lf 140746884644876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 1387172460931514421) (lf 8412580075608140677150) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327672045637) (lf 108861181181966) (lf 64327672045637) (lf 64327672045637)) (lf 8389566517)) (node (node (lf 102815008776339) (lf 1135014320159031342) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221912093) (lf 1144046260975550548) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294557) (lf 120958090969136) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513899808129212)) (node (node (lf 35736342749209) (lf 1135032463510175844) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 130851011411976) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821409) (lf 8781650062872800903194) (lf 17248821409) (lf 17248821409)) (lf 3260685)) (node (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 96766418878476) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 140752253354076) (lf 68726792478765) (lf 68726792478765)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p28608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc76543e380aa155420b84151eaa39bc1ff8f6f07c53d5620c84151ea932e620c8417082a32f465c84a107fe15241ef8635143d3dce171843b1ee6158c6954f7388763dcc6f14c2b8052018221bc2dd020d0b8e17184371ef230aa5facdb310422fd27bcc43b087e11047b985651ef134fe0b081691a7d3de6694841508321554387854f18fe058466e4f73885610ec6914c2b886e10ec68b47138c8e194410f4437886e0b8c21f855508321054389842b086630ac3878f5789421522389c2e309420b8c21f84410aaa106420b84150a9615243878713085e2f141ff805507c11c4e21f84411ead10de1718f59087e11042aa84370e253dc601880748dbf1b7c37586709eb7013c2008ec08e27106420b841509421524387871300aa3b2c1ff8d1e8e27327c2158cb0886f020421f84410aaa106420b841509fa159421b84a107fe15241ef83e10e1e1c4c0e6805500ae31d415080e71da71a8426c4c959ee60212171cf59087610f422e843f088210342058f5b1ee20b8c692805518a90b8e1718d2490431b4410381210c0e3a0404342e3885610bc2aa8417082a0ffc1f083e3093e1294171847b095a123c69b85b30b6e19c43868f750eb61d7c36186df1ef2194464a8ed3196a32b464682030a1e181c7a488209ef310547b74f7587060e541504f739d02181a171c5551a6e105c20a83ff07c2129424f83e30b6616dc20d84151ee63dd4350869f054219c41718f778492191a171c41b08321d2417186c09eeb136c07380e505420e0c3af86510c6e0e4c7ba8b3d191a075c4e54f759e9a39e27b9c70d0e2219c4150869f01ce136a7b8c43d1ee215946704f71885634b27b7c0a30c6e287a75cc02903ae3ae27b6c24b014d3dae0e882629ebf1b0c3034f5d8ec218e43ad4f59887a117421f842d1ed63d7c7ac8f6d1c993d667b58f5f085a11747ac8f5d1edb193450f4f6b886210b421d843d0882155420c84151ece3da47248c9b1c7615a47aa8da69ed310ec2208555083210542b18565194239047aa8dac9ecf393c2b18e429ebf10b421d843d087e110420a8f5f193a393471e8f6580aa3d8e12580a29ec320ac3de4f5f886210b421d84410aaa106c20c84151eb23d74326870f0a9e19041ed8c991c7605842b28da49ebb10ec21f84a11c7d3d6e21e8d1a9eb310c4216843f0882155420c84150a9615243878f579c8e327c2b281611b553d562508f5382c2152a792c02d1e493d460098f4f886a024a753c4311d4d3d360ad815f05413d2e2b284669e9320ac4214551885e024a2a6c551083e15327a3c421084e152a7a2c3511de13d0e018840507990a1e15e82869e830a6414a81789e7f15c42914f3d8fda200279dc02d1e7302142308f038f061f7c404477590b21dd243acf0310e93cde434883c9e6b0d2c3a383a09e6703c416b4f3185320a540b74f2f90ee21d2796c2c90d453cae273814d01e53ca60cf839e9e4f3c8c04247ed90d21fb2762cec507793c9604183bb1e471e0c3ef87f29e43209443387fe8fcf1f9c3f488728fa721dc3e94f1f822e331a78ec1c50b793c6e14e80ea8f87043c663476b8ed61f0c13f4f19816e11a424d4f178a7e1c7414e84a69e2b03940384f138942152a788c0e5034d3c3e24286709e1b0b24774481185820d2c139839a8f8f3c0c408476f8ede1f1a785c6b10e313c26437880a9e0f05d406b4f058d220a1a781c87710b51f563b587d505a93c0630a86fe9dff1f8c42fc86110bd05d63b6886282e305c414e8174998b331408b8d0c9dfb1dbc3f34eeb9dd603623cac8610f293bee34582bf0d453be64378792909f1e4406a47718ee2213c3314ef79db61e42779cef30f253bd62c285bc9de721bc3e14ef18d7a1c723e4c7710f920a4a777c56319dd3bb602e8b4b07da2d32746c0d505263a343c84eeb8f2a21843f14ee98d0a1a8a773c11d197d3b9635886709dc71a541444ee18fc20dba76fc0e500e91e5e08b810f19bd1db63b687969dbb1af43384edb90ee204276cc6b10e351c0e27781048dff1c0c33286fe9daf1a343808ed58cd6168258bc68f0e012c5619983750b4f0a4c74687e08b4707242c685ba8747168c33385a6873f0e8c14a839e95c32b8458a8729162d3b4e5e08cad02423252768c1331d9f00cc0464ecd86961c721c9c2c703cd0e061c9838105413b2e25083e09d933abc2cb88378fe2175c3b4c769106d3b1e7568eaf1d8b20fc761c8590fdd39de0198e769d830ebc1f14ebf806610bc04747b5909a1ed20f4c1c50b7d078e0f1829703d13af60e58ebb8b0a16ea75cc0851d6f097475ac77b10d21eea74bc0a1014601cc03880c706a60b1c73e43f587ea3a5a759c2370c893ac60eb825c9d5f0e942cb802b07791d9e042877d0ece1fbc1de4ead8b2e1812755c77f1d53212440f4ea78bde10a2752c5e908513a8e0da86709d43085430e4e9f89e219c274ec22501313a6e27a84289d3306fc0f0408580f6021274bc03f00c1026603e80989d2b08d40514e93858e0782748c86f10a11fd643387f49d1f0a4c3e08e8d90ee1f22745c04501313a263bc878590ce1e12743c0dd05413a16433879a9d071e7443487869d03210c41587809cff11a424c4e7d838a0a8273dc3510d7a0b9a73cc459014d39de21783ca8b83072c2e04e75838a16ea739c4a7017e136a738c05707cd) (q (ReplayFast.packedGroup 6 0x10a41d985bd0496192a207c5f30be219c2167c22f09d21bf4219843904963e0a117c0a908720c2c1678c6d088210fc21e822f19221f7420781611ef63e4c01480850ef621a43b984390496029c01b879b87fa3e2a207c40f081a3e52204c6cb0d9a3952117c0a9059e31b418582530872103c2058441087e1f745fa8363023608bc3c087790ef620ac43388690f7a1e6c3d1825f0442324420480a5028205a428785651ae2318c07a4c91994e1b446514c6d98661b446174bf5881e10345fa8dae8a1f0d8c0c642cf81520b3c28780ce908707f400d80a68a1f1104628843f0a1e20fe3658d268a1f10e40b08d291b3a34aa22ec4ad0eb50b3e1678409861610e4220843d1b6232946188363045e1e0441587bd04be098c11080a3009220fa171c3ad006210141e542cf859e0c2c21c8441087e143c2048ca71b6630cc7308363045e1dec43487a305c63e3c2b4814103191026220850f087e13a4167830b01521b0c21c840f08121b2c1718c6d177a32a46558363045e15bc6ce877b0a3a0504434847b0f460634245845d1e4a3262171c50f087e13a418580a90d8610e466e884306c608bc3c0877b105621a43de87a304be088417180a4908713a461b8c350ade367477c852285c705040b4818d02720b8a167c44108563e7c287841b061610e4207840b087e210c6538c331cc2021c7c78779028205a44338d750f36092c07a80a3059e006c0fe484381521b2c215841906161b0c1298843135a34fc6488c6c9a7f094c21c836313460e7c3aa87470a4226a42a4845d09562692421c42b0616103c2068d3f177a210c64c4d3f81521b2c21f842b0616094c21c8c9106c634fc77c8f8e9a7f10e42078c35010e1e0441587bd04be088477c80a4992310fc6db8db51a7e05046488da49f3f0c2c21e8db11862396c08d8f9e9f43097c0c682210282029a7cfc40f081a10f46188e3d1087021c3c0882b10863ab27cec43f087a397277cc1690271202e77c880a9b4b10347568da49f37075c5bb4f99836a07f27cbc7170a9d3e5672d88211ca53e4e207840d164e2e744108b989f2310a47c6c3b30ce13e262748f7e90830494420808c9ef30b0c1cc4eb18ab214325adcf750355210620c8104907f075c5cd481d84420d6412f47dd881e10347308c351042395a3d2c0111ec51e0e00981088a1f2f5408d8cdc8617080c1008c3285a31f7c3c140a98152110462842a78916147a117c40f1ef102a6287843d0152058469240a99a1602a4067c43d1a4902a606780a8831321243d240a99102143c0a081690dfa20fc1b18189022202a20c4c439081a35d45ad8607009220f4051886904421eec12f40a9887210340548607103a2e72054c363087e1104207840b107620f4420886710d221243cd87a30f761f7407a80f30312097c131830b05a202a40dc82a7045e035c3ca87b29923103c205883b10ce1e6c07a824b18c70b3c5b2c5f5043e07e241fc6fd08722d9440ec0491ec50ce6434881c819f143c220843f1102103406786071a4d0c262fa8646819f05a40a0883d108221a442487a30f761f7466e836304be098c0dc81d5019e044466440cf83120c240678339103f1fbc43087b3045d1fbe3e682928dfb10fc694450f888210fc440843d0872103420586fd1f1a32a46538ca5195632446ce870f0c0e328c41e883f108221a442c88490f7620d43f7881f1f1231b42bb854f0a9a108c20c842709ea318c08c850d0a1e117423d84a30872103c2068821177a3ac459c802f01ca06ac1ac8f7504c601340e8806e9d633ac4110864b0b523abc0eb8c990bae00cc2c883ce9f13102c7c44f8f849602927c6c43f087202941258d289f17075c0304f898aca38ca7c3c8411d5214327c1c0a7003a3dfe2fa84289eab15cc2a74d9d89d21c3c6ce4db7887a10fc21c840f081a36dc6d88db517ea1c3c6d784e91b3b15bc2a748819bb2080c6f946fd881a349c3038723087a10fc22084391efe36746548ca519220d9444086fd18d92206220843d194a2104424881f107a21a44408439081615a439c87051eaa38cc6514f5589d23d5237ec5750dfa328c37f8f828dfb10cc09984e90a9e147c29187150d1e1bf26cec40d1a4e181c41e88690f7610e46ce8f7b171a0d9412f8221014938ce08f850c9b3b3dfc2068d270c0e20f443487bb0e4610f421c8d9d0142029400882211ede097c37f83651c6638c42ba8f838ac628fa6cec40d1a4e181c41e886910023e0c6ce85691f0b0ff42334f83881a349c303883d10d21eec1b28f8183ae098a7bfc44118a210e47bf8f7b16993dfe6938bd5005239ba7bec5f503f93dee02480a09ef3046c0434f7389ea04127b7c433026602327b4c02901093d667b088069eab15b42a74e6f881a3252171c45d081e10242aa85230a420b8c23d8f249a43165c7034837906e0ef21f1c0830ef21dec43388690f361dcc079800b00c10b8e690842b07c6110462982e31a423dcc02a8417082a39ba171cd2108560f8c7b982e31eb210f422e843f088232b4734805507fe3da432e8a1e9a433dcc21e84411a4215a47aa8d1a9edb04d40d64f69882a3d9e12080a29eab155466d8419082a12842a58161189d34861718d20997305847b643e39ee60b8c21e845d087e110427e85630aca0f8c7b48f6687c7155465c805507c6105c20a8dc31cdf) (ReplayFast.packedGroup 6 0x1fb47574ff9841a3fd400a808a9fef00640384ff5841a3e3a74dc4551d353fce04c878b1ec209727f8c22101313fbe1e48fed8d2616827f5c40507913fa636486069fcf12bc1f04fe589420f7a3d2c3590f493f8e07280769fc3206c2854ecf885e3b3a7efc20d1d7d3f7601c8e9c9fb7045c0434fd9872e06aa7ebc5750a953f5622980550442029a43fc7db10fd3f4e30384110a193f4600a81f69f9f1a1c2c285a09dfb3bf43314fcd8e1e1d7206ec0dd10cd3f2e018804f080201ca7dac7ef10f53e7e2d783d89f3b15fc32a4f978b521c143164f938fb60b527b2c37f1f693cae01480829e4b00e404b4f1388a20f82765c2411d9311640524e97807202626d8c42103ed220e2298f6490ef114c02a80a690df0214000809890db053441988698016025a318c5df044a18c2433c1db03ba0a82430c45300aa028242cc44f09d23c4a41bc3a5106d215e0248e9690ab01ec7924767805a1d9a429c43b1f3d213621d8f9280f310ec03c481d874a2072423c3fb1d9120fe22c8db0907311547cb483380fe3caa406c44f1d950eee1d283ba877f0e941df43c1874a0f021dcc3a507710ef61d283bc81ef01fc07b40f580fe03d21eac3a707a90f661d383d881e701fc079409b80fa026a04ec07d0139025e03e809687af0e9c1eb408380f6020a043c07b010d022603d80888fbb11643ee47e988763e723edc7e90fb51e663f487988fdf21843f747df90c220323c6c7df0f19104e4348412801f21a400748179066205a407c833101d1e7e419879e8f5f21343d7482b90de20fa055c86f01552096437886c836321dc0d847b190ee1ec23fec82b11051fde42c87f68f1f219c3c7476390ce1d8a3fdc867108d1fe643388248cc7215c33147cf90aa198a3e5c8530cc5179e41c85e688271fec20947ab8ffa104a3c7c7f908250a4e3e782928ecb1f2c14941b18f5606c2055c78f0155003e3b2800e8ec71d8c0074e8b888e01f47454fc980620f2a7a1c3ad1e8520463a388109d5f0fec75743e7875e0f9a1efc3af07bd39c61d78e7088f30ec423c43c9875a0f221f2c3af07c90f861d783e08b1f0ecc2c743c7875a0f1a1e7c3ad079d0f361d683cc87970eb41e5424d88b2093273bc3ad1ced3f1e23d851e909301542298e949053212441441f1803e07c40844fc5880601c27e1c57b054d3f0622884289f0313b47c0415382a60a82153c42b054d3efe2278f129f7b105420f851e909720ac4254fbb875a122c1e74fb98e0e18c27a9c45709d215c47a94f6788b23d9a7dbc03108560eb4245840507913ed61c88faa9f671adc0fd4fab80963eaa7d8c37f047e09ea7d7c43302663eb610680909f3f01ec7cf4fab809a0a827d4c6c30f9b164430447b385261f3443087b304553e9e22a84e90ae2152a7d2c43302663e8e017808c9f2b0fac0168f9508c53e7e0148f9e8eef1f7c3bb4f9f9f2a01e2768c42b1da13e6609487029f2b20043bd80829f270fc4231407987e6118a03bc077002201e27c7c5f5046e07da7c5c6d10a193e1e01f8c2a9d230a4c3318e910f950936029824d01453e0e346870082cb05941504f8189d619c27acce7b0fb91f4614987e90fa11e76434879c9eab17dc7cc4f3f80a6090c0534ef983ae018a763c7730ef721a43bd4ec5876210a2717ce2d0d9238ba75aceb5187204645f44eb5822a04846bc4e638d761c72730c6d10c0d36de01481d7010a3ad413143e380520f8a6daceb504bd36ce12382a09b631c44127864699670d2465981769b5f0d3c1734da5849639e2440c40d08161b444404d9d8cd617cc2de864a941f285c507872b142534fe2b3850c99670a641cc4cab8d961b446594c9186c6097a636c5f90ce102a621d80a898c703940d54bf58bea07e23dfc7df0f7d2e76237867091033e1c30348518d421d6a41fc8510cc520f612585f510851e8641987a0903b00b42cb8766902b0ce440040a98152342a3dec13b01191e9e41e8869100110263ae881d0c8d0196215840880c7019400080628f4b03340d5457784423ae2248cead0b2e3b12204c3ad08121472244c3570e39102624884890df908be4308814819f17e42fb8670815302a421c8441087e10f40678c910f4a08bc20486c302c20294050805300a21e9c3688e610aee398a3d3c1611cae39642bbcf75049e15dc387875b03560b2c15047a59ca61b4472d422f815211040678c91087e220421c822f02821e946d98e551cc20d8c2b2811f0496143c25587a7173a20ac3de8f808f4b1b4469144ab8092028a117c0a90882033c6488409110210e47bd822f095636cc72a8b9d06c61e923eec24b06111e960eb83fd04c63d647a544ab8da239645cc843f1cae1c3c21c840d0496029c00e80530ae600442a7854d084e192c77a83fd1d8e38ec1e584ab079d08be21c8409087e10643d28e61045e398a3d2c419087e10e43688e571cb208be3878f54819f10f4220822f01521b0c21c8433019e04cc1678f9d194a1e947b742cf89d23cfa067c2cf019d1ea6024802f00e51e8e40485f18fbe1ea2167c22f086610fc22080a90d8610e427482cf194e32a43658cab0ade367438785230a3a152409680c702de0d2422e42cf887e08bc05486c3059e05b441f843304a610e469485f11a551bf620784288be313a42b7870f0a3a152423784ad091a1d6c1cc8297081e))) (q (q (ReplayFast.packedGroup 6 0x3940d65185895a0f828c1c77d0ef63b0c40083bb08c211ec2aa85208a4f01141ec45218a42106429351658ef61e148b28082a30300b487e517f80e201cc0e08e92a2fb01c403981c1212145ee01790aca2f31c1c29d5177858e07921ebc04507ad45d627a81590a9545ce018840110ad45c6071902aa2df17bc0fd516d8afe45ae1c781aca2d33c0c232516787d643aa8b2c001012d458e20d841905ba4586084915f803e07ea8aec03f07ad456e79e83baa2b3045c8abc02d01054556008801909de04b4214810903e6024a8a9c07100e602ec433515185ba0422856c4352159188e201807509760f8230dc61b0836188a8a7c637229b072c2dd46b5838207820e3c025038e0a82359c6b30d6a10a28a5c3410e114526127815f0149451e1f58460a28b0eb42158428a28710cc099851e8ecf0e941fc8766a2831ab416b513f868a0b9a89ec67d0a0e1b5289dc19f06320e7289cc05508a6028a89bc6a70e1144d633e82af22670bf413f5131809e0f8425a8070a25f19dc0bac0d502ea1a72577c6350e3d2a5e19a8370850f0c841434a9395de2a5c54985c315212bbe57785d10b962ba2577caef0b8e2bb2896c43d08be3c8429b4eff8e660ac434e8eff06e144ae4018462a253110423190f10131449e2f4861e9d63137c758512589d2115421451239f021b8428e51218002020a88fc43f08c544768788e8aa237155c22f5117846a17d422c8f671d9610a400d8155222d446601f91131f3d445e8018f7ca22b15ec094851d1cf6107c32551138fea1ffc03c5111823a4384875510f86ae1c82886c56308bd439e2bc90e6a217147c29384dd0d861e3c41d8606a213109c30e5107825213bc28f5105884e147a881c485091a17aa880d0ff1e0643aa87fc02921fb047404150fb8eee118287cc13320d143de2778108a1eb039c06f82a0a1e7115c0b080a0a00340043ff50f18f1a2022877c78f0ffd43b60a18096a1d7159423047778eee2022874c0ab0ec90fd61fa83d8a1cf1bb428e50e588be438e3fb88029deb17a4327824108b2093477a861ca1c33c0c04150df80521814740ce8101094376014884d21b73c0c04250d989c2104a86bc1611d950fd62e383f48f73097404d87850f7143562b785228dfb0ebc37e4491874a1242869c4f502ed43462f48646a19f1a5414250cd8d6e0b9a818c4352061432610690c8a1971ddc030416b82d60282864c235011e028c20d801b03ed431e2c28670a14713cc85150c589e613c485447ab9e921eaa861c045088e025a860c539092a0f8237ec4510df942fe112809aa17b100c42bc453009e3b0442b83e0a177013c1d784031019426601790989d3b113474e50b9844a3a2c3c487f71f3d42de2c583e6a16b148c28f868f0d6619c231dc4e9094215b41f3863b0a9142ce35e83510e3542c61f4880ca15f115c0b48f7aa15b086c04750ab89f213dc854c59b0b3a19c2853c7f51f3d4296743907b0f1a208a851c5f908514286425878aa13f050c792509d89160ffc1e4509b841a024a84cc20d011d425e2b6851ca12b10c430e50938bbe181274ac0491d29420e0668074a0ab00c41d6842d1f920f242cd905521064042848c0e901c20a827c8c4e9086215b428f8523091a121437085eb1f213f86270907f0ab63a147f0508f8d1a1682846c4e91d4d422e224878ea1134174044508789d215b428f4db3848636ca842c16b02da0a82743c55b1d0d420e27c8428a1030884051507f828a139c07941678af214720b2c16702c93c2622983af1d4d1f3e40787ce893311a424c84831e12204a821c3af208541f602c82a0a0f7112c0a48096a0f3025c74480829d3717a474d50778072017a83ac02d0b2e41ce82e8082a0e317d474d506f83ee07ec0e0834d04a115662ac8508a0d710d4835506d806608542a8506b842a024a834c435043602422c7c1b50b1d419e11881f6a0cb112c0a6809aa0c71adc6d7506182c2115c7bd4f638092111622c8f6287ab11142d783d4a0bf021482ecf23077917ae2f685eb0ce1412e218904aa06b17a40ff90350c3e1a347c7905b836a169282cc6530dda187a82bc3d9044216a432250558bda17ac80850539f0219c42f68428a0a3173c531504f8b220ef2826c3ad085a10a2825c61d0c421bb432d4ef59dea1912824c4f905ca0422823c20f0c39411626381aca06f112c81b50438bd23f02820c4ed09de0b9a763cf691d8e30aa81fc5ef041e07da81ec0e7035940ee0aa80a68c1f10b42cd859d07863e04292860f085140e627b86709d8b10c430c86f30dc23e047628670a06f053404b503583fe17bc30e5033886a00bc818c215011d40861e583c9204210a2817c2c903c140b63bd8088a00b00c4802502b90ce01ba814c6e70ce1409e21890258dda1862811c03101ca4012386c70d20214086279859b2021407e3b0875f0d621c8280ec3510d7a1c827cfc4451f3d406e20a84210c39406605080510541405e2f4864f0c393f762268fdca02b164430e501381ca01ba808c487091e19c2743c4df0a15038e0718e86a01f1694310500d85a2020a805c0310802013c80283cb079201cc2cd8e75095e0f92804c34d05cd3a8e07e84f709f23a8c0fd5007885a1674310868f079d11ce23980b0a00b10040278070a0071afc6d750018f0a025a7ffc29b03c13ff636486089ff7) (ReplayFast.packedGroup 6 0xcb61c7832c806b1c4c0ca8193084e00d41c787610eb6193431a848d01733e041d1858e806b279c3898193032a027427684ef205a271c3118693233e46bc204883d006a02e24e3c19309de13b48168a2b16ca091404e89c701bf037c7ba49e781ce0272196c2110659065624581950e27148409989e6832b1e2c04e84190dda1ba40ca8033079e16840da858501721c4c2778427083e467c05ece7b0c9502e621180bd01720092389c0e71079065637486ed0f1613b427784270832107c3898195079d1c4e37486ed09da13bc213841f002a27cc8cf81f71cf61c4a4f9c2370492087c17381fa832b16840da858513e619043228e7b032927ce328873d043e192c0fd824905cd27c637485a093cf1e2c0c9809d09da13bc2908a2b205a06744e3c7611eba19345b249c587f200ac02f4393805a0212165c4410131064e34f809d059613bc213841f01be133c25d84c71f021e2c41e8f551cf6191c3a4809d01ca1e2c27784ed1eaa0b9c14d8427083e39ec3238651072610640bd87230a42064c0ce91150b6616141e389c5239226dc4e58a0d14320ab40dc8259016e2c524e2c9f1138e174c4f9483d848a0924150478b826a1a6637885208c471bb48e04517840a4742204c2450492038a0cac1fb046e087a04ec40909de13b404e81350266145c0ca8e8504a6271404e810d0d323a143118205010e1e047b084090a2e088458946238d323a1412981950812107c2118419084e13bc276809d026a04cc41e85170a2a279c110824905ce188c10f91d103f600541e786871eba0d643c58cce9627097c1ac869f1eb9188e04e8135083e108c20c842709de13b4099883d13ce08847428253032a1a6468e810d22ae1dec40087790f0a329c3c08f6104920b9c28b821f23a207ec12f825d003600541ac81d12386188c7ae49e79d0a094c0ca840909de13b404e81350266145c4e24699832a0274099869917b527165b2869f20591a667428253032a102420c842709de13b404e81350266145c28a8699043e30044e28b6503ee40b400a8687079d2716122824905ce07ec00a83cf0d0e3d74589839513ce27ac0f085cb13891a66129869f205a2d947ae839507460a0c34c516b8ffe118a832c7ff08c93a16204869f20c921b67428785089621b2897c77b222f20042315065a0ca065420484ef09da027409a81330a2e145434c8a2b205a2d947ae83950505419604e851708121a1c5158ce6a05b39ec89f875a94570e5c3288760832b102404e85170a2a05ec391864d23821a543438761032a27ec4cc8a2b137a293415480b3225d3d662cb83f7077920ce32691268f0f0adc8974409883e108c20c842709de027409a8133107a3d648cf8237235e445c0fd81ff0a2e04cc0868bcd2382102427584ed0f0e42a467d47878b2220ca204d1c10812164427584ed215220cc63e4409a3821e1c816844b0c9a08842778427083e021c3c087790ef63d843c288011d16026401b840908c618fc1f48ec11a9140b62c884eb09da13bc27490a9106635aa3c3d1c104421e1c2c884eb09da13a48548d1b10670fdc8394787a0ca20cc3c380052059445e7ac919f046e027409981352361329e27784e9194e469c8dd5073805a41ca061c0c300491e2e274878a9eb3109c27784ed013a04d409985171cf60b9c89f875d049219343288f81036a087c0fb483d8496028c88b801b03ee3df47ac864d043d027627684ef083e0274125916b233a20f437691c1200646848cf51d58b660f9a8e9c6970511371e1038dc6a3a337448e7c2011bbd47366008c0aa397030401251c59f021ba42468520a37b0a2419451a18dd21a4c290513786a60d3c7be48798d4e44dc36a882510f139c62468f80813b069404e85210de21ba48d084d50e9606b21e2c76f0cc50efe2968e7e813b02740d640c58882026a04ec48d0a26069427684ef09d2109c211838f07060e5c89f91a102f203140608f81233e06d40fd8025013a00cc1e291c1043d027620f84e909de0e0c0bc8f811ce2009c0ff8221053e10641cb8395071e144c23d8141084e472c7d1821f03c2193430c80770b220fa41df809d23890efe5d891bd189d027604e87870ef61fb41df808517a502760228447013939c62d98e70a397101c26c8753143e47261fb83f107fa2e4a8e3c44108c52bc679e846295472a8c57851c59a2e46f45ea51c383ae2df2600c205040630028e0c4270832193430c51bf8fa621aa8dec02d1e4e0eea8ddc43b08c546e62208c8aa36f10f46414b81808a00e45c051b5807201828d9c4270832024c00a81fa8f1734d462b90650f163d8412f8d02a363109c7c081b5043e07ea8d7c1b51f0146b602b8ec0a3570ff48d4c0392251469e1f88ca6a34b346c741c3f70b2e2baa419d0651d0620ca589c63f0c6e1d5a551d1a51546174c58951a58baa173c54e51a39f5601d2578ca9515d617445784d75802600440654ca79cb635d48328ca687b7129c1ed84daa34313bc27480c702f2400c1a9919f9eaa3e028cec4ed09de1064211841f0496445c41e900316ca3df400a8f6e907b069c89f883ca33711ec8cb51998bbe10fc3c7519788ce18141f48591079946560939162a327050424a853ca323045c27080f2a31f1dec8ac518d805e01c28c5ceab0a150d360fd81f7069a0914150518989be10f42095187872e)) (q (ReplayFast.packedGroup 6 0x187a94bc3f7223d4a5626f8538a5270b748af81028c53137c2ab862923ce3c86790853aa52307fc7c7480d875e2032947c23723b54a362c28e74a4f7158c23251b18ef649ea7e3d1b11f8e455a42ac3a510a915460198550a51710047e4528989da42a28d0c43b07e6468284bc4e9212d4a1e277812f0a490376943807101ba01ca943c04d0096038c4338076a50b082c16d823303e94a0e2f782db03f14a0610e808ea173011485c527fa12201d293ed21b1e0648c278ac0491e2949ee40091c6a4f3088488e52778b5e292293ac44f085149ce017820d011549c6082841f01411926324853aa4df088474b511b887a446a84ac5ef21293d4e2508f52a4db00e483d47718ee221ac36a4f8d87623e32935c205103949a61fd87f383ae1fcc7574fe587fa287a7cbc44f09423f947cb854ca4cf015489552658a821c727e1c4ef02523f0a931c55f08cd498610a8ebea4bf17bc0fb525d8896430284ec03108020f22801c42b213904060809002a4b700cc245902c8f1b0524225855b09be1e32269c4a109a5432e22090eaa117112c04b4f51825a3d4438147f3a1961fca6cec4df211521fe1f88f9e8e1301247b346ad9b3a0b9a324c33d0d5a0b5443f87088c8719242108642a4b3128c2a552578e3e3d141a5832aa4ab1aa436a52538a5e036a928c2b70a253bae33a869c952f02cc1578eeb152d41f633f827e8fcf0ac433a82ef0d520dc43f386d28cf319e483e524f86aa1c7a926c6a70e153bfe33a8efea4971b7c3ad52498b2211ec1e052478de2148a922c6ad0e15490e15d8ee2a483164483940418082010c3f7523f86920e72142c2bf0d160a1282bc44720ad48f632986ef0c3d48ee37c861ea473226c012484182aa0494420808d00321054050517d86a645f291bc1cb04a148d63438f2c8f1b1e3429c41c5838a0782919c3650d9a1ce2918c11d010d447688e884ca45f0974156825ea45b08440ca522b825a024a914c2010242021a8fec4410072075c8fe515189de4542913c6f70ce110de277812f086d489625285b7054145ae3c2916a8fcb112c3f25223888248727c4c3af1f114886273855d0a71487e3c287ff243b0ff4231521b8aca119290cc4250c951dde01f83f30eed485e229805510c20f840a084950a711dde3bb8078a42b0af414151e980aa201c8f4884b082218b2909c44f1fc93a462508e90a423106c0fd4815902a1432907c425004943be877845ea193083486441478082051c04b520d807200a423188010ffe200c3bd87850eea3cac04b805f021a0504905c0cd034d482600d85a31d81481e0278ec08f1b20b43c68096a40b07d4901c01f021148061fe91ff888200e423187778eee01828fec3fd1857118c3bb8c2a9f0f0fcc03c87771f0d47ee20a808ea3f301240ee81db23ef3d3404f51f5844a3adc0434f6d87163db28f9c131042e022a8f8c433025a3e8a8f7c2bb050547b61088131011547ae08f850e9d573aac04350b18aca047487f88530ef6345c40091e708ce42c468d51e988a6201c3ff884b0ff214ec29b8141092a029c1f382210b5218ca0cbc19710c1479e2ab91e5887a1192726c43f087a3932884c4192211478e01883cca3c30cec3e851df88b201542d98ec087eb00ac40087ff10061fb43fa877507ea0ef28eec43f08c9476e16e81f890f721ec3854af187ee2bc47ac5057808a1e143fa90570131432611a90c9011e004400a8db10145432611a841508363f4486451d9886a087404851d786c6098a8e6c4e1022603ca7f5c02f085e3faa8e1c11f0ab6137c7c551c180560fe41dd51b1805a0eea860c4df0ff21e142ad907b029200dc86051a78862109c3068524a34300fc1ec519f840a02127e3c10d1f8d46767479134a3173af41e3500d8a1a4034411514382c22182895c3af07fe203288ac6ef0c3543ee8c58086a1cf13a421890e6851f0aa406a40db816e39fa069c0db051e034a83ec2ab0d39329e0148ca680af015c83e502d885e0f227e0c86d0ef13d7621d912e9e3700e4220805f0eea44aa748c4e9089e1522742c3f9007211043bc877d0f0a1dd404c809700c22714059833f03720acc74643cf80660f3a653c039088243ec02f4b1588d2120a589c3af1f81160e2c18e909563043c8ab4aaf80aa114c1f04aad935e266e4d585d113352aae1ff83c695530fe42304aa785863c6c1ce4a2b8882271a50cc57b2285283601883ce87af111c1eb49f3805a020c4f3c77b1002271e1fb8462907b110423047e5829a3c923dac42b078d1c4e4d289a7076e26aa311ca1b144e0edc51c4517886604cc04845138cee1a72204c54106ae1c7a196cc7d0b2e32120cac433026e024a0c9c2b701661fba06fc5172399027604e8ab115560bac557409d813a2ab41798aa8813b0bbc17e8aa6806b00d437886e90326027437684ed09de109c10f91af01bd064e2778427083e08dc328919f1cf6191a06fc9f303ed02e63da87e4813b3e9401a86e90de2144c0ca819309d613b427784e9084e107c04e82e71cf60a74124864b1f0216cc253840709a1027601a86e9032602748cf8245017218fc31b80df0ebd02e601a86e90dda065421380b8806b064c04e84ed09de1064389851513ce00d48e9832d205a102404680151efa091406f440983261c4c28a803509de13b44f391d3065a40b47ae848d233d) (ReplayFast.packedGroup 6 0x16be1da8e690b2e16bc1d18b0e906b0044222406187ee01845e747f38ac6119a0bac24b10ed0186987802b17b6018401b87f280c318ec9878f5317b600ac99b8439087e10ec21e8061188630d4250932a80c310f4206817b1ff61dcc400883508ce32e42b1802b1d5e165c0eb87f10bb601840318f49056e00ec30186cf02e94ce63b680d4997332e461c5337a61e4c645ed53318da204642864f53a61e18ec5ed931908764cc47a98c049973115c65c533587ce18fc2a64ed98e7e3b62999c1551f314c3e9878b1ca66310f4604532f9ec6195a987d30717b54b8e3d3860894930d1c1cd47d58da21822248c5df09211d963ea8764908f0d2c38f463b94920fdc987863b25b2211a968c0931abd211e968884725c54cb668092df19854b8e98c8b468c77211c96892e30c764c6421e8d009e9720047a5463ba5c64b4442393131b020154015863b0b2e0ef476188031e963732989d319087633f2971c84716e14b464238d02a1ab16dc1f34847908e33526efc43d15e1211e5a290d51bbe4b4402a84532626498c7a588471bf14b465a290d525a201e47a58deea5a32d1486a93131bbf377c7a58dfa9bbf4b8c0158dfb0aca075c4018775100e3d8403180610016377c0a0817f25a1377e40485f110021e748f591cd1bbe024c6a750d5968a33cc996807924c6118c233856921aa33c402a8439108d43562198df1015237dc09b90d4a65b2d149898cf2a5c74b8c6f9463b886618ea86ac6f121a9475e10191d6a657165c0eb932987ce16a441b463b875e18ea968d2d110ed4c2603f9308a64f155c5b450d589d24352992c36d0e0e1ce2990c05526411f3e23487cf16294c8e88f8cf4a64312841f3531f84061b4498ec5df0c0d3f4e10186d1023e3f4a31dc63b22494c6e21d8af0a61f2f6c5248b23261e4c5c606530f94920fdc5918459049644e4051930f18094c660158af0a62f00ac98ac43f15e1211e25083e703ae16a442353139ff62002988c43b007e4c32987c03700f210ec1fa530d87ea01e2756c2031d594c2e382864aa61313848cc4a4994924c1e7b19305876a0e8c32b85971485429e0568024951b159470f4a49951a4c141fb8ce31be63d8c32b802f143e429c98381e9149216bc69c5307943e012403784cb1476157c69a50a7809200bc1da845709560e8c52190a70382078416481e9149a170c52450a7876a0e8c521806f139e133c2e88a4c951b429c5ed425b84b6095c54652a981760a82648c2031921429e98283f72552301421d884d04962bc43ff8c0d0002429a954c049180a10ec4268af10ffe00043fa92a9181a116405140ff814610742108457004a07f404f80c101fd143e0a2850ea10707448415305979a4c0e01790bca603151c3ad4fd582823f52287c1110a1d093e1278876a5ff1ffc8f24e618406398297dc4e125f54bf611091388aa7154c25a854ea5f7044c285522b886648aa8d9c36d0ac206323c1d1990ffd024e10882dd0256458c8d9878301254be609684ef020d4b7e03f92de86570b7419552f785ba05ca07fc34f01fe05ca955c4332555147e738851f0dee3e02738c5231ce2148297ac36703193b9e3cb8ee7199505ae028816aa5e7101c4a452f1875e101c44a52ef8832109c30f51a782aa041a6dec4310c36469c3104cd999be048466c4da39b4604846de406b880601aa791c0891e460eea035c0e500d508f611e815f013d01ae035807696bf138426f8b5ea5db10fc21e8e68a5d710fc21d8b9e975f155c2b18baea39710ec21e8b9aa1b7086437c861aa08f00b473ed0db08c5370e5b7856316cd215e2f790468473155c2b18dc280d744e411e886108a601240ee823900d63b041f080c71cf908e60ee9139047a08e44308453075e1c24024885725720f9c2d191caa5d3086491d50538862414a973c11d1d0d4b962188619084e147252bc41514ad4b8e21d92e1807e0fd2953d2a724c54b7e273878e81eb139c0a280f4a5bb17bc11a81f8a5b717bc11a91daa5b310fc67a52d78abe15a473552d587d646ea969c5ef0c314b461108260a07313e481c52cf89da46bc804c1fb201207da8f2c55f23c94a4e2f79292a59b007c08152cb88324b262138620a58f0fa440652c59002479a961c55f087a45a2960d16901054afe22b816101494af620a84210c414066332866b0b493d367a69018a57700dc84052b9818e0a820f2c27704f20b040f2505b8bde416c0fd42cf88621be409a82ce9f7311247dc51cb8092219c03591caa56f1c1c52852b5805a21341f592a6a5670ef479e911aa5634604957cf03243518a620686289d47109c75152579e16495a437c44110dd2a5e0bf8a968fcf1ccc3f35155886645528b3c43b22cd44661fe9118a263100c898510d887e44327f0c1131fc118ee227863a904301ec4104dc7840a371a8e7c205239d00d62be8034a2770ae489d528384264a0a940c4352501149e2238526a48b0cf492251d588a247523c5c57d0f15450619e9140a29311648a4502d806640b21e7c42f079d163e2fb858ea3a70af48e942878d220a1a52bc4210c3d285e52a8a170e66295a956d2a708c548ee218923aa55713bc58952a987da3e7a953cf3d07794a9622783af21194a8e0ff85910c4104a627781290a454a861a38250a53f1104578529d87ee0ef479e911ea53710c437c92998bde)))) (q (q (q (ReplayFast.packedGroup 6 0x7fc01684431f1e06cc2cb83bd20e64a9c761810f023a200c6a68d4b13ce42146a983850ca21bc42b78fcc888700b42cb83bd20e63b0c0878803223e35421bac221235208d42fd802d076a0cb411b929d190d01ae0358cd4845b1fb482741e9888220043ff88030ef61e143ba8f2b1e4a05f483b41db8e0a283c396872f147902e608b8cc080d70fdc0358fc7017201243b3809f02b608f443383970092027c0ad81550956108489c823d0e1209d41059013002a07f46d7866b03b616e40e741db8542038c03780150d42076a035c1e91f8e02e4384806b005a124469d41e99f8e02e40248767013e056c11e87090bf607fc433933b04ea0e5c32a41db83fa0b346d78665051502e67e3806b03b64cb41209139076a101c312809502f617ec1d18597156a2aec575825304de09c454880b915b1076e1da8fc70ece44e420381db00d602540bd82530bf60e8c2cb8e0b15760e5c56c833301722a440f48ae9037a08b43d887e106ea0dcc15282b105d22b241428aec81730ccc0dc82ad045a02e41ba41db83b616ac3b38fc7257e44e40168df51c06110c57845ab9f8e1d9c89c92bf0fd201ac0ff8207076a101c2ef85fb005a01ec1d283a30b2e0ef46ee8aeb0fe21fac32a8f490ed23674272878f072e4c1c271827503a220dc2ed85ab0cea1dc23b3c2351f8d076e016849080d70fdc7e3802d03b61d9c830870900d61fa473e476783b63f1c01691f7048244e495f91cb0b2e1d9a8fbc5fb076a0e8c39186550b2e2bac99b840683b71c8c7e385fb26561c2432a933b03b60774024823523ed4cae0ff87231f8e17ec1da8849080e4cac50f51cba39639f2995d32b0ca937766f88b7b1bba07447c3533b83fe08d413b533790923f1a99ac55d08bd4cb60ff932b9ece006c7c74ddd9bba0e2c11a8274a64705647df531b8d924c7298ac20b1f1d18be3178780a627006c00a8070a623013c1f246f78dca1bdc7c08671090a127c7de847900320f827b6c57b01ca3db2983c5df0c05142626f8508a60b081c63d47838f06447a96fc57b1c5149c622091c721e2026a912c1211a6547062088508a2b7088413a505f8b22417a740c4411cf91826304802d1d01443622887610eba1a84388910b80ae0f849128ec0a1e7015c4064fc7805a4a7c6244f6f805a4a7a4ebc2fd13ad3d7e23d878a9ebb456c23141a9828206a27a9c141034d3c8e3bd87ed1f8d12261d78b130c8e449427684889e1f12347874eb780aa0f8269fc6c91a7d3abe016851d0a4611ec0868f229c1b13bc097852298db07f47aa8c6c9bab3c0c7954d75821e43826afc43f1cf932e608a810f1b412e1e2bf875c8aef15dc89c4a19a1262114168919e89cb1794272878e8947128c6ba406187ee01822d7ceb7233d05ae21f816a80c3018450c8b871a06357c2d78f53087e374a2d7c02d08b232e46e58eaf15e23b0c21e880308ce15542d78dce9abf383450c8b70970f01847068a191a062e1c6ea88611ea610fc21e8d991c4a05a46af810f20e93d4e0308a191986340a5c3c883170e4c4c5b84b87970e4c4470d45af80aa16ba714c1350a4116be0b084a1266a16ba70ec2b9054138369838a191ba1377e21e8e6c9bab00b465c93151c39330e0168af0997300b498d4a1980c249ac67949e78ad2119a420c9e7010920e67ae8084906b114c7bd47a5a4e2210231dc57109d220e2317cf49212516be22b8161014d01861fb806082d7177c31740618c7601842d783a5106a33cc3d2816b002249c48798dcf087a28642ab8d050bbe32e422f4a199432177c6824a199b9e373421e83a50a2e10cc2bd813303fe350c03f92df22161fac23d91c082d71e946798835074a21047b7816b0a5210f48f68dcd1432177c88d8cb9a65a1ffa50cc4df0aae357c70686d10232143432ccea9100a446a0b5cf6f10821e94679883523da330c32c8a19221a340422b816121e605ac95f8053048e32e46ea46599c4a383422b81610aea43cc0b592bf0da2014c6d980e716b6196471486ff0ac62c2a661cf6f1b9928661d287ff2612330a3d2ccf3106a0e943d2801124e243cc50c843d08c620043ff8f370fda470423d8ddf19824c2467a4ddf99ea177c96f8d4b0a2e15ec09981ff1ebe148250cc3a51c06353421f85df223e01fc40087ff08261fb498484dd238237e423d8a188f4b33cc41a802b1bbe4c8c7a991ed10021e9479b8d0f263e34da7a9d31726091e964018775100e3d840b0857521e64afc7a98037044207fc4e287a504bd4c167b78dfca4e300440098155024a49c265cd0f516b520d641a844500aa006c420824d229211641258cb896b715fc5ad4b0f8f4e117a2d7c63b00c216bc6e88b0f26094c3e2cb83a314852c3e7b18b468b5f16bc987932b168a0e94830802f1f4a210478a840323da2c3c6f7911b0ffe37d49848d48961f394c5878d72a6572d4c0178f15080637ca987c5af1ec6092c7fdd13916ed16be67985af16893d4e047841523da21040b0857521e6006c04784190836153c0fd86bd201132e68f68f7d0d5b39ec35645af87a20e94024906101ca00bc7d2884100de3d8c32b81e923da16bc65c911b10021ffc79b8f530bbe4c247308d449ea73784756c5970fab080c3ea4cb99a960e9403f84e71bfa177c8cc883b1d5a376a2d7c5af1a9a2c3e1d28e030bbe4c2441d8e611bb9) (ReplayFast.packedGroup 6 0x11ce261918481f3030407c84729fe31e147f8530d807e10ec1fc930ca6d742a49455125875a10ac892536981460d4c050536788621bb44195365822e020a1f9c3f308764402845c0392115444e88991a0a6c701542298ec0a6c3110474b4e298df238a29afc13123b14d761fc8fdda23e43c47ee4a2b810a1dec4008a2aa6b717a42189124a6b3038c0305357885e4d560928fa2a6a7184c4e753518ba63a029a7c8010ffe1dec3c2886ea69b44a40008e80a30700b48398085021a460a4ffc1d70eed27e64fc89ff05e62852560c2fd05de2b029a5c7850ffe21329a4c56523b94d1e01483fd1cf9459640091650ffd4d161f58e36a68710cc84c52c388821ffc90d52bf8ffe4772957c43120853f56328838d0e1e15cc3ae4f4f821e4b0c7954f158cfe495275bc28d05a927c610e8f4e8013002400691988f87047c78a458b8b164b7467647b5a55e43fa2c5c7c300aa44ac2c587c301c60ffc58e8b510abe47943da84df169e400c01393428f6b01542298ec10b523adc24a843f100e1ffc42587f902d63f5429c458b80aa1f0c89587c300aa114c21f85fb07fe3adc76084950b524afc5ec855f23ca47a438388070ffe2f7c42587f902d6088443b81410a724a5426e8bd7228a10ac24585790b161ed44f8851ca57f114c1ff862501c600a49049343268a4774400877b21fe3cac08d8ee7257e34329a1c45307fe3adc25280551d8217ec312842b09164d0c3da80cd1d763af42c285a1053621dc343868d02e6136c27785550a4a477408690e0a68b15942af8d2ca687015422983ff1d8216a475b84a50bf61894215848b0f6a3aec75e85850b420a5c14d88770d0e1a34075817309b613bc2aa8525021a477440388090be2212c0c58fd502d52d2e2c585ba8f87038c3e18b4b01c62c74858c3f700d51f0e21f92dd262e345c5e983af00aa00a485883fd223e346473e8801040e1dec6848f2b267a1f0a9a0c77b1002487299fc3fb00d54cf611a820b1d2945e624f9178a6770e0480f53378052357a996d3090ffd4cae0878d68a2f302bc8bc5307a0220f2296bc65325ad14463618510a5cb15e4376843125ca440c30c4e0d8862383296ec0e325b744645a2528989d64a2296bc6ed0c353f461e383cd08363f4295fc23504160b740fa51f98bde4132846c4572119454e10c92da9a7f13840898d3ea0ef294420489bc9f6b1b249834f158da2144274ac4ef025e41da1b0c3611f691c2601884051e2905968648c3481c705940718165009200c411a80ff036a10143844d75841e4b72384ce95082a08d41e583c922a63fb211ecd7523c9073e018840501b9038e8b98031075a012411e8709046a027c8fc815b02aa01bc07181b3004a073c058866f0b7149c67db8deea48715a423252419002447a913cf03223d46ee0188405244d4166210841520b13e7e8dd90e31f3d489e848807082cb05946755205840e375a901c7a7212505968648165179947de11a903ea397104429d4bf98aca155c5fc51b1887e10f46215167a4860c9a815d21500ed05960b283f71c6d05960b280e5009208f411a903f013e00540ad902a9fb303942bf8fd8a10f15ec5864cc5998a04540908cca9b7b00b43bd87ed01060ef41dd810d1b7936c62189086906f15e4376875c8bb7176c8b34165809208d474a8421013e46c40ff8db1002a06cc8e581dd0872212403d8cd519da059441b8cc0a39707fc0fc834f04ea01bc16192a8a3633a541fb8439208d36c674a82351b61383637c8e0ca2a7012404f820f25ba497c1a7801522a51b9637292269f8f159496b4cdd99ba043c6644d63841607da6a0d169010931be7e38c6f0236324a65cccb91ac6046c6a050d3a1a604228d4cce3023634428bcc48508f138de0358cf290d3050c43491cc9b43368408d81211b7536866d0811d1c6d03be077800e9a77465469d861c8ec706bc3b15151877a0eec6dec59108f636f28a3c43b228d3546218861b25de3544291422d805a08b2842c22103a209da83bc2dd240941d668881211a5d34ee2f78d3aa09f045c4364fb39f6640226d7c21906e90ace15980391d2e025c0dc8dae975f2ebc5d1855d17513f36107861e95d716445754fc7823a0484634480b962a02d44054eb38f320352758c6cd1d61134e2ba84d29cf3109c2924e0b887e32da6eec26f04d207da6d7c0b3067e3a326a9c1b303f9202e40580d49aa304349204d3b85ba187c37a905a90af164442b422d845a215a576c56917511ec606a87910f6208aa575c43110ad2ba637c84310c412b6688d8c8295931e1474b4a3d8e0e2a9240ec44d09ce05348bc43758df236f2035c81d06ea28f4103806b005a4a7c63d4abb854208ec13d8ab58696191a3f8c11b189908ee11d87f080d701ac40e4a9188ae05a4050406b86ea01ac51ece950872330a41bc10f1f291f862fa8eb280d701ac83a84430fc231223f8c23f05411f860ff87e1021a043c66084ef086e0b740a08109003e07d411092708fc300b48d880828ecf432c2edcf03230116ae097915089230b748ed81f5084e480a221c11d19dd0dd65a2837510390e163878309846e0c22116c22d10010dd6103837519d23f1c03581ff070a1244221859723b60b748398427021a041a1c2c1ff070a476c16e842703ea165c00f9073021a0422248cf8f003639e21c2cfc700d6)) (q (ReplayFast.packedGroup 6 0x29b61fc904694d706843aa83a094d329cc534850114d5298e19d8f3294c314c41a1924c94bf0bdc92a45d18ba2298c53845d18ba2297c2e18a608ba3172c2e88a6ca433107490c50518092027a6cdd3cf187534f64d889b30e4a26ba582cf2f24892bf615a851294bb297457e85d320a12bf653885d514bd2bde4ee89eb0b9e2792549ca4714a6173c5114a6589de147243ac8752489297652e8a64947f2a4c6884a37946e140c2828afc946f2bdc2838b04822328fc51b8da7022235a251fce2d1ac2044c6cd4a37823e046469e4a27821a289c51f4a3399f2048408c8be29387105420c854e937328cc51b89c30a5a26e275aceb51a1d4fde68a855d1a1d28de2978531146d483e0cc834902e52c460cc8b10a1ab08c40d9920f03f932e602c845121a92a4e65c8a9294cf33145338bd09cf31d4c77d4a41883639e206dc53501b528ce5208a330a6a26ea717d3f71c5e34429fbc6cd0d963912588c34916214fd61d693f38c22167a9f8c34b1c3948961a381cb1c392c46869816e95430af40754a9f9e8603aa549cbeb02222fea533ccc5179204645eb4a5d94ba17445334a7594ea2a4a54dd22517bd29d653a85c50ba6173c5504a7594ea17242e68a9e94eb2a6c2ea8b1094c729d42e38a62a1a7434c08153ef804607f207fc5070a0a2552029c1b300a603fa513c5070a0a289a9f6c3f70ecd269e51f89a90a02269a51fc9b1145e140c51f53eb80a6027a9f4d3e90402081c71153e9982e080c62053df89723b0425341c383864f7a1ebc3f1109a438c1eb518d81ca101403b4fc5809e03947e2487f81ca013c201918c83d300a40f445f380024f1a2a1c04510fd0f7e2a18640839b0f7c1f08585039a19c475d84f90be62c4a7ddc03308663eea7cacf9527891e36225878c963301141f88b1910fd3d2e7a5918087eb00fc1fa911aa0bb00ac82e8f689feb00547fa52c38882050c04b878525854f9e017808ea7cb052485f53e39e8a190a9f0c23717e9079e03682c704d2079a9efc1bf00494f7635c871890ab10c427486ed21ce148c23d810d10a94086227912b07fe408402c8b4b24254f6e086906aa7b3070412853d787d601aa752c4591d494f563768520a7a718bc04344a39fc6128c0b1815d10cd128e7f180e503563d941bf80710946219a882c41b22094f467a2835702e205dc73180c102114f3e2f781f8a79b1afc80453939b9a075c5bc4ed58cca3b52337c66f0cd613ea991cd8d0b2e36120efc29b052a077a934c02b24d14afe220937b21954a4e2b2881521951b5e21d86d6a28f430c87891469f13113c7c4504d8bd2115482652038aca3e128dfc10d0aa1425e216909c9f2b00045784f05a3324afa58cd0e3238d13d62ba84f526452b0e108813a957f480c8ee477380be3c8c3b946d988821b5e03d8f948da7123484b465f80ee01cc026909086ef1aa436991bf05ad0dce15d8f04860707049c942f98dae197c36c428d86ee0a341b942f586060bd455f42ed85da0c0417c8ac295c34a4c5708b1915c94f2e02784010062401403984af251a4c429e4d07b0f0a1ffc1f49262a78f498c878907aa75710d49d553c5a0f643c48f253c3885e3e8a9e0c0310802013c03a5395823a343281ec57f20794a4e38293949e2b0bcc78a515584264a4a11cc56504711f9e19887e68d0700748aa4631889a18c2140c68305014dce21a9372a2f313dc8bc53bf805a33aa31dc1630c754a3e2fa928e8c1f0eb430743e380fe0f8a8f4c44923d10fd61fd83f4a16b109c85a51218d7210a2860c3fb1c6d1e36860878d0ef244829dec15510c14eee0199002a773050c80053b7824a49ca800c4410072400455453b58a5e343a9d9c44b00fa1e143c7800d20f540f61ca903ca32f43ec3c0877b08f63d244009196970f0e5c5c34839805a0fac41c4fe7a516478c20a8fe6a6f720049bd87fe9e971dec7a553b18ef6200491153af88824c629d6c77b10024a5a77acf6700aa3bd2052c45901494eae10a85ef011e10a400a810103f51eae2ef87ab21254ea633785a0a74f0db468a53a5884218629d1c4870791029622285f50496006c00e8429014a04047be50bf889a42fa77cc3fb1df14b861f792e0a51f082c94753a180621014038539f88822bc400091289be708146f94ff780263fda9cec3b713bd4e6e31c83550e3547466e391d0a733006c00a8072a72f08146fd539595c24e5458cc72d16314e563928ae296331ccc58c539386a64ae2524c267058229229c8c2051b914e3e2cb8c0a8d6b09a435a538d886a4d529c5c387035918f631e81cb16954b9e973811d214a208c00082d121f93aa62ab84df0a163aa440291e6a71316441e75387809e4e162c28ec08bef00c47e483c90d2617da9c1c4550c961914387865ca7031614808536b8bda1084027909d26d611bc1f05021875a0044810527589ea0ebc93a4195843a06529bfd0190c314df6009906aa6f71e743c288688bef17dc2d04f9982b23e629bcd12b0022400a9bbc64f070b11541c250c7811e005480446e789e213cc21384550e1e1934419861d0c821b9c86353758aca486c40083391e6e3f4a9b9c21d0dde20ca9b8d28b1fda42722c6c1171e5507260e4858d0b791e7e0a190c2824709fc091879f0f890a061548280a6df37241008dd6a6db04546224a158e4a28528c2c1db1481) (ReplayFast.packedGroup 6 0x1aac43d45479156144e39688a689a311049a344b589260f6a1e6c1311d9d0f064fe82eb14150de63d3846486ef151c1ab80c70e3a19b4253431b867e02cc3e4431987f23c6a18bcd970aae365215ec02d1e4e0f020e3c3b1075a105c2918492837f1b047c6419984e63ffc1d04107948248ea081c1c7184d019e03382bd1dc5022e1a58743074101a6773819917ad019e8e9921506320c5c15e808b01d60b64268806717ae485418c83170636144c15e808b01d60ddc034921506320c6c0818349020e0de430081bf13810de603482bd011603ac90a8319062e0b6454f806706360de2083d21506320c3425a80e300262c42081c069057a022c075921506320c5c16c8a9f06ee019c18d89c90206094c083837993422f4a083c6010d92041c0dfca6b15f6141c537410786fa2f7a081c2bd242a01a4033808b01d6041c18c831705b22f3c1bc8319062e0b6418684b510ce004c0818a5d03332f2c0898bc88117485418c831b0342174490a838b00ce13440df831706320c34045865f13763052045d2150332019c03484d1062e0c64186808b0b9e309c1e683c7002610644ec899d136a04240788be68b9f27749ce89e481173b3c045437780ce13440df92150b9e0684311408b81160244009841902120dda311c31706320c3418d86230cbf022c38980908c47174461d45cf80ce06fc90a831706320af40758bdb05b300bc04541f58eaa1972033c2bd03ea0684075921506360c6418b82d90a2607d40d0810700d206fc0338623134a26ac2e789ae8c47047466b820519c5144e4f6899d0a0e277a033c1a1242a038c1bc84d106320c3425a801300ce434c7738a5c896b0de4433865e85b307d40d0810709a2485418c830d06360ba428989ab148a28a45028a470cea1aa425a8797146a0b643eb87df1629144e90a831b061a0c5c034810715ee13440df8513144228b452983b70c02217a289d215062e01a40838af70b9e485418d8a230c021dc20fac10700d2485418b8af7242a0c6418d85d103e912069c88de885f326ec6e641f580d2134431181f5079a37920fad215061a0c5c0df84d100d2188c42f82050a26041c18c831b057a004c081886b090235a41c681f505f23922435ca9f0716373242fce45079a0f1c389c0152421144e311810700d213440df921506320c3418d82e9057a06642898a9f1c89144e389851313551c4e3008a928a2728e45228a29140a144c5234623820e01a490a8319061a0c6c17486230e2626843b88601148a28a450285138e6219d43548a5f10e221ac42f87d31d6e144a3b8c4d1037e34ba2a5c6011a5d120672282051c210dde4ee89e513b226744ef89b5076e03c46b44107857a1a2c1444069899e485418c831b0996174490a8107071601a418b831901160fa426881bf06ee3d0c5eb8e371a310dde90a838b1541041e90a810713364854174831b061a0c5c26584b90632174408393f106ee274426881bf00d2022c4dd437793c227b44ec89e3137e269c4f7886b0a5a2c12083d21506360c6426585d113a212e426881bf062e0c3417482bd0536041c03483a101161c8c4dd89e513c227b44ec89df134e11a433d86a910e21dc43ef85930901041e15e921506320c5c26884cb09720c6c2e8829b03320e3c2a580e5061a26e420f810706ed26e615e921506320c5c26884cb09720c6c2e8829b03320e3c2a580e5061a3cfc4dc917506ef078c1bb49b985360fa415e80cd13a626e438e86650511274e5d18c39195a00a478d454b81220a2420a84190cca152c38e89b91bf101a615e806901d5274626584d1242a0c6418d85d119fd272618c831b0ba1270651b8a68937f1cc43938ab893774e5c60349a793da27644f5867524a926865178a47076e288a268d215062e13440d084c106360c64520830d057a15e44d089a70741268690a84d106360c6426089a10996290418b830d06f2219c9cc81fa934f0d1c0fc49a189a2068455044d1a42a0c6418d91d30a4106fe90a81bf09a238724cdc37b1c3913461a39282837f485418d8317037e186c186826b279d071e9958da6837f06fc90a831b062e186c18c830d057a39e40e391d306ea476430d829b14d64b2c0758199071e041c1bbc37709a2174651389a689a32d746be8d5903ae274c4e8873113990dde0fa82f9067a266a0e3d1d3242a0c6c18b861b057a0a6c0e3864d01ca0e8219ecd33022e2f7a17cc2f9067a03c44d4873113610cf6505873114050be64dd8731138107d64d78a0901e226fa0e3d215062e0c6414d82bd1f560c6c30d8e7914d606fc4e192bd0bf60c3417480e507423cd439181f50146489426881c7051219a433980b101da0cf4513837705f2292c52985cb13a50dde438886b10be1f4c1bb914114aa275457e8a3086ef28244e48afd14010cf64d889a113660cf41bb44d180d229d20fac2bd242a0c6c18b861b063206fc14d8a6b1cf2039479a83751f56476495e85fb061a174400980691622434c14484d103ea19a49ef9225155a289c7738d9a8ba3485418d83170c360af414d8319037e29ac73c80e51e6a0dd47d591d9061a01cc14484030972199c2dc85d1003e45ba2e8cb1121a607d44dc85d1144e29c20e3c29b038d29c66dc8c39021e35e24e1c417084a18820e3c1c7014507d695e89c32592153a0dfd215062e07040df830d03e9))) (q (q (ReplayFast.packedGroup 6 0x22cc0de82a50166198246bd13501663a3a147c8fb20be3dc42648f83099a3bec25f828f07ee254446f8ef31d310a3e4ab88d71172242c0bf828e91f7417c67b83b307623ccc47d88d9097e0ccc4ad90a712f648d434388e9099a3b7415681b904b222ec48e817f05de1f2477050a79f060edc83ec4c912911ede46b83b711a50c6e15783b3075e1f2418d81b9113e3c7444547a18f421eda82fccf70e66229a82cc35724c926564bd83b712b524d68138937126a1c9c495498d9a12331c08a8bd284e3263439a89728213108c010810904e204124c8c9910e661cb44ca4eb786aa18e49ec4bd18646008c75b4ab587660eb45e841c788461a240e34347884a10741a38ab4a09b008c7c75013882e005c047428f81660a3a138c5411e8909ae1388425004609ac0fb4ef387660ebc77948ed9dfe227a2e5c8ed129e174c4bf45bd87660ebc14b82c10b7a172a6ead0131ba9094612881f6a08f1a3c24945c187660ebc31b85c0a04f409c4ca872f12e9409e39a872912ed26464c9872913210c7e1cd831386260c7c0fd493191d20b044984ef38c6a16e2497c3b3075e3bcc497501587660ebc4bc8f1d11c93ffe3588f8c9ffb24cc2e1892c9023292440892189fe7170c4534fe9927217144ab4f9fa6de300a7c1c3ad19d523f64a5894f0e4a254247ac8fd11e93bfe77f888a9ef3101c265806e9ee30ecc1d686870b493d0e2038983899e01ba2e5c98b1306172c4744ee9884a105c77486a30d0e18624c3cf43130d3d5e4a585cb12893d0e4c28733125d3cfe492894b0e66253a79ac98d13161ccc4984f33931e1ca44c64f27822e358278ac023002e007401092389e0f07fc41c4eff8b96229a3b7c017003a10743b74553884610742a94ef79e3a1912779cf1d11b93b8e1fb8e409d6f0c540fd4e998b8e251273cc143137d29a62b28a68888f0fac223802d1eb927ae2128417043227aa722c1d1019a01ba70ec3ad075e37568e492f09b4f02d415b8f070d3917de20d85f6955710ac2458aaa9b3713bc95746ad846e1ab26cbc12702aa45526bcc2dd042645826b7c02b07f24aca6acc13f135934ce21e933497e334cc2ae8d2c94e32fc4538811b023e2f5a23cc0110026127c23c841f07c135065ca88531c79336668a82011a0d32b64f7842d07950a6e14d87110b75275611a89d48b5f08142268225000216ba438cf370672158c36491c11fd101ae591806b16f90efe30a87490dfd0b1e1638870852314b47978edb249a0a441df4c95858209cc79a4c158e4a1a9c89e4bf199b22f2a5f3c6b70e012f46343859e91ff0a5414b829922e123f647f873311f929c65e8939514e230825e8ccd917e12f2602590a68f9302cc19a87c896bb19d4398869c962f0d1c13383a08e971d2c43d46178c2e3e0a588c51b162d2c2605a828e8dab03ec1a786d4960b0b04136839a95fb06747bc4afb8916148257bc4051ee12bce897808695b7015c1f34ad38d1221ea55cc293102e12723ecc0f10fb12ab6154907c9543141c6654a9f803e3df218dc1bd06352a4e32081cb0c8d29d680c910e94e72b6c57982ef15a529c608f8bd094df10b41e44a6b839216f41d9802494d311049bd8464817702ec90743798ac60de47fe46ad8bea3df46b186ac94bb1b0c94c4871838221c2525c5df1929291e2768524948b11046a04a3796122c2c3998ade946b122c96f4a318afa491a517c4030b66481a516c1ff27c128a631a875a944f45a48cf478f8f0a177c3c7800d1d39288e7a690f52715147e738851f090a1b92510c5ef042648ea50cd2892595282e2ae8d6e941320040ff8dbc940b193c8934a0385320a540bb41238a06048a500c7310a023c524fec2c705921362083c6f9020d20ce3778213106527be862904c93d7187c37186f51f19279620886028ab3137c3648558836706cc121925e814f08542f784590496497c0fc801b0046029c08089b893c707fc80a49e1805a1be491d861903fe417a05fc0bf27bd277e74c81f68fb30cec16b81510f421f624ecc3331dfd275699981550032027a422c12722a920ee3838fb90c6610442d48537092a4c4205ec1c90179128e2ba84a285a30814849883b108a1e141688e9d0002467a4e9c53b04421c1432349d187e23e7a4e4c20f20b23a9a4e0cfb30c3d26fe9a590c2937317bc21a8428936b075c90049af9d7a4d8a42ac1f703f206d416f90108adf15bc42a49ab8aae2a624d3d36902e5269602c85b71d81268610a925e8ff70fdc93547bf8b22409a004c225107621147a480090ff61efc403863104be1cbc8ee499b8b22286243ec3f922d51f1e2f4864f25d11dbe8be80a08cef49bc2484661866a3a3c3b743058a0a0c1433040db8cee036c3e3869c90f70b14351487186a64aa23b7c67f22650a3e1408ef3051d0d0e279854881b302d406c42bf8a6a0d0c06d924d102e21f2064c68b057e0a22061c0c90185035e05a846909363bdc06b46d5862a4332330c67d04fe1f143b7880f10e6120c33086d490d74f74785861e90bf0ff488f4797887e49ea3b8c47b27111d0e09b91d88e27110421f8bc48d5716a40b5465f8f0a1f92317c5731ead188e6ea921c8c030ff499b45d187fe4d8a2e7c62f1ed11136112844d1fe501061fc91fe801310fc41d87fb108a1efc3c282250c623a7404d825f245e0cdc00485330082) (ReplayFast.packedGroup 6 0x22c1428cf7132623f42ea88ee81173e0c04584bf033f3dc42648193913a22541db8896811703fc5698193033e252406580ff058a0a144c7808b06960e744f58ab5132a3e0a0cfc4cf0986064c33080cb01fe0b141428193131e0d2c1ce82e912e619fc4ad88bb0a022ab43e2880f096e2c544b2419381fe032c1428cf70846105c20e8193033e25dc51284c3096e14744af85490a02337c2b08d2c833f325444a83ad002e00741d78f42833701bc203419387ee3e0a07fc1bb032633dc0d0892b0336067c2b480fe8343064c0dd84bf124e09c47c14193837624cc67b80cb050a24dc0cf89010cfe3cd41558731125606847a2891505e606dc0c98f3e8373053465f41b78962160449484fd097a249c13f8b15101e1f120d0c1bb19ee24cc398892b033e2404155867f050a24dc294853f0a8224a446780b70342245417981b71e7e06f473f81b8837b06ec49982ab0ed6204a0dcc4bd124d06de0dd89330556068448a80b719ee06dc40c91e10372172449741b7816e3e0c1f6849c834302dc0dd893319ee3cd4142893707660ec435e8edd21664e6c31a88f5130e0cfc0de8293102e170c73f892d0d26249a0cfcefb037633dc79a8285126e067c34a8ef31ffa261a0cfcf8d1e6a3bcc4c38ffd075a40620c9cef306a9032e0c98efb0376064c065819b02f603fa0cdcf71125a3e0c2638927076e133c49240ff92023dc44968f83116203fc49383b7124a12dc584892881ff3dc4496868909863cb449285d311b9032e0c98423082e03fc25f819f0a4a06fc06582851155032e1bd82e9033e008425f81a103360b1400e84b301960a840db826511223bec0e34265884a008c187834d2165071e0108423020a071c46688c3120a03c455041c78042108c082826504d6141c45a81c711a509ae66580f11111099646088ad038f0cec15480b31d1e2ab20dfc19f0042005c20b808d0846066c082855514ce0fea07fc193050a108c1d8841d075e03fc14e834b06920d140df837b12ee248446d854f0d16129c489896b05e64ed207fc26503260b141cd80ff038e0994109865c838f064c13290131ee2270c14284250846105c01181fb06220ae429188cb12ee23cc28282f881ff09940c982c5073610942118417004609ac0fd83110a46109420b861f03262ad40e388f1119225ec07f854a84d709940c982c50736108c20b831d0a46071c1628f8310f63ba434388c912f603fc2cb8d2e84cb09b4142826b131e0dfc0c982c5002e007401082650e3e0f1486a82a0878b108c20e815d24b10996212904d04ca4fbc136ccf7050a09ac4c7838b1f06108c1d68023002e007401083af1cf63d1485982371f3205647c7903f020a09b40ce806f25e60f1436686cb174a0fbc72a43c59a221b241f583f917310bde0dd8892832706ec4498cf7114e1cc41428023002e0074010923919ee1cc41fd810d02f6108c010819b034204144528889115622140c983c51121064e059834b114a1aa417b833b14c61f643eb85290326211c5778639113e06f444643fb9e2a067c44343c5857239ea186c6930c410ae621280230d7a0c3c9cd81f6850b0a144548cf70e4a229a147c2b9068a0c341ce41bf884a108c1a281be850b1c1467b8423082e1074142828f099e132426188bf096e25d477d895d0a3a25a42a489110a5a02d41548e7f1a5a20642b38eb2851f3dc4142828f129d0a167b885830e0a33dc39383c512da0a142668f711216132425f895711720aa44a18f830966258c2e0901507a60fec06b45c1875a005c00e83af03a201d477643c58d4e33dc3938f830cf6170426784c9098622dc25b8efb12aa25841e289088b8333dc39385830b82172c2e28ad312a9171625f83b3075e174c4708f1d0b8a25622e5c941097e24e22e0c6a719ee1c9c7c183b70b822502142c42508461a2c7c686c1061a0a122e0cf83076e19ec2668efb096622cc481893b078b11a4140c593078a0a022c1c70503763e0c67b8935097e249c138cf71099224b41db892483773e0c67b835904e21c1439489351322132425f8f71129e25741db897e83733cd40dd81b9130e170447a43558b92261a138c27111510a3e4bf8f8307d20edc4ae86891e5a172a138ccf70e6a417c1478355204e09c49cd86651e5a23421aac28f20be3e0c25f8f7111c613242e088d709660d5431c939b08121c7c33286a50d7a14a42668f2d0b061edc19a88e511c2256445a867d12a523961db88e512f222e44b1867d855a06ec05a83d31571160e46f8939128622cc49d8917128a0ab40dd867d016a11a4198858291c73dc47c1899520f9198677d890c851f417c7c1828f0cc212fc47188f709923dc446b48f79f0610242648f7111ee252446f89430c6a3a6247bc9950c6a23dc1db88e50b9a25e247bcfe912b1238e7c192350992235c82c86651e59235e4a88981076e257a330ccf70e6a3e0c1d983af204e23e41bb833312c2198491a8efb1e5a3c744b689090d1225bc1528955037a0edc4a084cf116e02d48ce466199ee09c44689026851f417c67b8735051e409c13888f911aa1984468c8d11ee225b2468c8e31de6171c4b74661866633dc39a8f8307660ebc91a8efb1e5a3c744b689090d1225bc1528955037a0edc4a084cf11ae22da147d05f1f060ecc1d784c9051e3bec78e84cd07ee23dc46889451206)) (q (ReplayFast.packedGroup 6 0x1a4414380cb0e02221444b86a504ca494205dc8a501c233dc0f380bb00ce0ecc1d787490e7a048c1408f1d052201b403384230762007420e808b0daa06ac2a780fb017e229c4558889112e036c44c408b8046005c00e80212472229c45588910116223c43a86788523019c190837281b70ac406d428183ce005c1d6801d075e3752139c3b327e9099619b885b1e5e022c38540e180da099444980e111350996033868504c909a61918f0084cb067c44d41e78176019c09f842517a1048e0368892817702ec0118021002e007491c8123033e33dc03383b307621b7a0cfc06d1126019c39781859ffe22aa091c06d1126019c375868519ee038639b88a6817701b40338023002e007401080bb01da4124449888724720614070888f054a0bec7c686730d1e048c44b40e180ce0ecc1d886910ce102ee533888680db019c05d806700da1a3c7ff88ab01c2226c03383ad076201b428c904680db01b444b40fb8d1e032e1d683b10a36124a036c06d00ce032c13480fb1149060e34288a681f7019c35881d107660ec431a8671113e1a1477f40cb9156229403383b3075a032c34693f2819711ec06580e111363e0c03681d1075a005c00e83af1ef2064a074c19f1f05038667b80670e5609b445340cb80ce02ee3a788a48117060c140406d911601b4452806704e61d3c32d406d9116019c21283b300460ebc0368f1d0e9e0c4c408406d911609941a3806d0582019c21280230e7e0c7a036c425076610741d7827304ce3bda033c06d111622940368e1d002e007403780730996133c06580670eb63bcc476406780da005c00e8e1d00de01cc25c80e101d2039426784cb1152032c39188a505f21d1c033808b056e079c211841d0a920ad434e885b10ba1f4c41280bb058e241c14889128177108c20e854912c225dc15f88d5069202ec1cc80ed05d2450460a891b01f6231a163c30514020b1c48c88c5068a0c4457e42c79db6494c14888db1242232c07d80ba856f01b400b801d1c3a01bc03984c5112d060e294852d03062262151c02d2111079e0f388a6850314c44444265884a005c00e841d00420ebc5498a6b0c81079e03682f4830f4744605406d914a01b4454418387620ebc06384a6811719fc33a890e80db022c3918023002e007401081e70e0a060c132806d02f615fc3ad84c3096e48e444b88990a5a1404148882f0ad501b6132806d0306079c382808b0846105c0118017003a107401082810eb648e40c384c3096e147444b88990a9214042968db8850309940368885075a0ebc203805b01161c8c3a884b1114e226433a8da684cb079c1d983af1e3a1c1421283ad002e007420e83af113e225470e807104ca0b1c325888d0c560fdc1f88e3e84cb227c38283ad0762007420e83af1112154c05f889907a614d41fb8e3c8307022c1d983af1e3a1d4c151808b0eaa1d4c16081e70d4e1c8c1d983af1e3a0be41d68023002e0074010840700da016c44f88a72472221415b8b5d10b6218c797876d05020994444888d06920c0c44c852d01b249140bd818311220e64188888684cb18ac8a541c183824a820f3c08b061e022c1d983af1e3a079c45587410e8a061c151806d875a0ebc03641878046005c00e8021030d01b6036840683cf079c455808b0e8209944538893111a276417482fd23de223a151c89f112a172445341e783ce107400e80a30ede38720f3c2f90662107400e80a30382028404583ad0046005c01083af03ce101c02d88ab0e821d1431c82f709aa195c2fd830d03c20a8c16a834b030f224c91c818711090d2e1a5892912ce1f9c48c434b81b222c445787e711790b5604587230f221e643e988651dd624cc16a891e861b109420b83b307623b740f6830c8663022c187c74711550b56354833105de0b5217bc2f707620ebc06384a70ae64c0217cc2f9114a10940118ddc85f30be445382f59c3a005c00e82f485f322a404588a50d360ecc1d786510b7223b217ac98300e50b162f78d7885231c9c14842b9826a28c2155c2192479014e1218052851f0c0417a4285805a0ef2140c72714c109fe2288a2e83cf07040f342718ada2162136c6850e9509ae22889a484d30d2c76c408b8d86022a132c2691d6d071e00a9030837f114424441bd80563a120ddc41b26d506de20c86e68343101482a419b883642d2084c43f248503fe0bd858a81e3112427240cb9152022e67b808b0196008c00b801d0042229c39892388197068426582851156068407880ff01960eb400b801d075e32540cd40f1834203fc0658285003a263c1a581bb036e2434147913b123a232408484cb117603c446c84090a823d9c9e840f182fa03c465f41b7834206dc26588ba836f06dc0d08cf7050a263c258896503763e0c07f80cb069606f41ce89eb05d219d41d983ad016a2ab43e087c51db6203c25e895b08d239fc24185290d8a3b3414086650b3e25ea0dec08b0b7a03fa0ddc0ff050a022c4c7834b019616f41d041b78116229a0d0c08b0342262c0d08949036e175447441b781fe032c142898f069606ec4a481bd036e0e742128023162e358a0dec0ff050a263c1a580cb03760e840dbc5d51261068604580ff01960a1467b83b3075e068464a8f1d132623f42e489888343022c0d08ef3036e23ac46f85c911cd06de7798f571de617542e689848343) (ReplayFast.packedGroup 6 0x27fc4f7800520fe33c20e3c1c7011e0e6467983a719d63304624842f075a0f340528cf48733498467541c7838e2134022808b0b5244a41108801137e17ec4e8843b074e33040a6807f19e217749c18cf4838f01144e8843b074e213488e808b10021ffc11085a90f0a330403f90370bba33c40e393831a71071e0e389a0811f33bc0478cd5087643ac9708cc1168a4afc0178c4926b210d494087bc811f33bc342843b2632023a08cd0c91891023e1cc8cc1011e2d140718c48811f0e9c0478b4519e200bc08c91f319d104661d68cf509c204641cd838519ed0e665a2802f07311a2e2fd806118910e6667391ed087633a4368820307311a169868b45206633ca0eac02b007e10ec03c87771eba4ab43ff880303aa1a043fa877522ba202c4e2467f842a17bc0e389c08cfb1594324467b8aca0d8c8f58261067e207a2a9c23727c239ec32141f58aca33cc67485970aa5069621d81f50aaa06940a090c30cf31e143ff89c683eb0ed41d1804513a210ec23091470ffe05040d281a303ea415c6908a428ceb1b448e08e608cc313cc20b46498aa61dc43e1464180564a9a2a9c6d113ca154a31cc459091118c622c842b0b95185627786148c5717bc1098ae88c2b04bc162433788660cdc9f34607842e2dd22f3c5e9204917562af84650f46143a2e5c4e9091117262a293db031915162a28d0706ce33e22e2c72914a11706881851c8b7f1bcc36945bd8df208740ca8137004e45422dcc5690abe3812085d0c31d1605041108a9f021512ae2148d0e85b310ec02293752586153c660421798fa038c6e4418b805e01242558f7b0442050412e8e45031503d621d937501ea085c16c93590126375a07ac3a708761594232880109be20242f887ff0ff21e749ba81132612051407a91b30c910b660498c7a842f31749ac8d468257085c09582d88b3f32149ac8de88b17024c6874583876a165c1d184071439159e0958ece8aa71b44719454f812633a2296c455084a14b22a5c43504363bd22a3c4350bde3a822a2c363274d150623d8fe08a7f092c0fb452d88aa3a7c20b407f80fe436228dc55f0a1e352a28cc4550845144e2d785d305a1144601688408a0b465c04344e5841e4d9a267c2df03f5132e2b192c0898b11542444017802e2f22061c0170185130e00b89b88387005c0e144bd802e3a9225cc017275512de00b8e9a893b005c8464493802e414a244c0171efd10a600b9070884b005c3594423802e428a20ec0171d4d105e00b8428804b005c01243fb85b6091c0fc43efa6361e9c3cb43ed802e084c41985e908b23a94125928317ea497c16f81b5039219c432584f103cd0f66202842d079627743098a1e8203005c2f4804908b23a941258da502023df40e486450c9619341ab854503cd0f4e37c83be878b08e46df43bf9e0e36f440092d4876f47bc81543b3802e4d6a1d8c5e907d610ec96a92ad0ffe164480d9056875f3ecc332866b201d0e163288384875b4cb488f43a190da1574832439d9f26179a1cdc6cd0ac6205441e43998b2e4b8c4e3408f829a023a004d31f040600221b9c02f027641aa1aac7970d9a158c40a434da79a07ea1a5c4df0aae14321a4c22108ae12aa1a3c6570b7e49da19bc21101490cc62f789c085f7005c17d90711cf50c8e5fc8bf6864331c42ae8c7681e303c43e7431f879e11ec21a85510c420434288431b82423e2a18cc6d10c0e22045874313a3fe0c3e3c282b2861b1b6c814430589b60ac426c43038ef6200442f42fb88aa0c2217cc12705ba469a17bc5ef03f90a2634b82bb05110bd600b89c885ab1bb42188d5103fe3abc8c184270f7d0b1e7db8c9c857f3fbc7e442b7829a112c08b9078856b29ec53f83b714f90ac63498b9c854b2004901429184223afa143c47b23c50a061fb87f284e7018464642698e521cb45294265a1e24f920f6d0e10211079e00b8e6322421c720cfc2af0f92213a045c43b0116213205cc087017233ba0c9c6a11f5506165148760830726fc1eb911d016e0382091c04f08a2100c1f040fb85ba049c074d2cd03f9038619f87b281b7075c6e740cb871e1d8205fc11b040e021a05dc5df00121812047c557228d022e87183d880df00ac18c406d974e2e943188b8280cf4f148768d4c8047081c5254021825627c200ec34f03f9005e010801d002e225c033868f1ffe048c011854719ed007625f80e8802f11ec7c1801700420074266806d0325007600b8021003a12cc037806d08f6048c0118f8319ee227446b83b70e5a252a037c0230042019c1d883af0d623c5a036c123004633dc28980670d1a061200ec01708f6008407484d6802f008426484cb00ce005c00e868d1139007609188a5004633dc03383b3075a007439693f312f900760338fff00da260200bc3b3075a005c00e83af080e01bc78e8ff3113d01b6452827300cd008e01080670e9a2292010c06d1126008c00b801d004248e40458067033e1cdc0c1408b99ee019c04586dd0dd23e32045c067002e105c05d808f011a0c8c036842300460ec400e841d00420ebc4499239114a18541df8269114e1c8c39e80bf111e022c33c86b70daa07b442d8b111112153c4468edb112e494c18d8899110a12e473940bf817622940338417002e023404782690e7a22ac036889306460efc45387230c2a008c010801d2472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec041862500f6418407280f10a0613fc87785e50cc61e640698997133215fc32d40f1874e03c46fc459f963231222a9cde51f3e31f46f493651b2e351a236ccc3040a4e4463c870916e101ae88f88010ef6020c0868e7d0fda1ffc312857b0aa6094c2d8806b1f6e122c7e18b7d16b238a408a8ce880d7094c27e810d00f6181c1dd83bd08f616642c9806b1b6203c4236406b84a6181c2cf806a8b6301ec66187830c0e137415345538af6020c08681ff09ee153c6758fb709162dc45be8e2904022dca2a7c3bb077a06c423d8591220a412a27bccc3040a181c7db8b70897b03949d0424d9d963d9c8a4824d08b2055400d86ac87d7083c1f544ab847e0dfc0728f7d226e0b8409e81a2892f3124660933d19d111b664180e316f50fd664080e316f10fae6ba91f7046a006c13c80a3013e0e2c52b815520c50f4e1f583d287b331ec1d7c4590bd2092c3ee853f279e39ec00d903a8363018464240d5a3124b1205ac56501570474960400f816a01ec06a87910f2606c4007846d0156045c6774247848e0de60af905086930ecc6f3434782423ac2085c4f9021503a616e80e8850f158c232880106f221c42c88286863f087c4f442d9a0220f1a0d2c2051cf9046637c8a0480c73fd484d405387e2018c02991f1023210ec0d2884c83eb04b42198215012104660318053025a3b3a031c3f100c503d626f8557102a479a047d2631c85018e67780f500c6023c029843b023233548758c4901c6069207ac063011e07d407a90330b3d03d60fa805b00a617ec62487a5215e018466a8de701ea181a0fac053087606a43d28cd521d606960d28b44835331f49868b3480c706a40198063215a33ca031c08f035200cc217806301a24f9c0fa81ff07b107d632b81f481a33d8c624406380c62d1488c8cf480c72d14312843b00a6046466a90eb101217c440187750ffe1fd44038f6110020ce42b2842f22ba46846248cf319ce067c2de85b1097a17a424b806309ee13e406890a90cf60c7c10e8ce88353023c0d441f5880a287a0d4c0530232335442688011e6e159419c86490a9e014a08cc7a51891023e0478cd5023201144e88045278e014c6798435033f33d467984b719e104660478cd5033e04646778053035221344008f37067217ec5a28ceb025607d20d4c2d919cd0466217808f008a274408c8dfd011e011466a93c700a610a46fc411999aa21344008f37067219f402289d100a6046442688011e6e0ce433e842f008a4f1c02980930955067e047884d10023cdc19c8cd500a610ec98c8cef19d619f42b38ce8811f01140298125011e41a44e881a9033e34e20d4c053024a3b3c83489d107a20cdc7fc92730b062e5a0d2d2e119d5067e02981251ff2023e02289d119ea06a4047819f0bf6014c0928b4519d64d542fa841501ca06920d4c19f00a64d5c5a2419f99ce011404585b107ae21344018775100e3d844df80b700a604940bd81d7066e018c2a881ff033e098a085c2e5021504660498de0811f014c092808f03520d1c88c8e2720da014c092808f03520d1c08c815926fa3dca1a3d0b9066e00cc8358d388353023c0228053068e06a44e88b88868f014c85c8e07271a2dfa0d4d38d1a05023e0298125011e0cdc019906b19e5046621d8dcd1b920fd46e7408f80a6023c9ab8b5300a60494836408f8bea023c0298125008a1a144269355223a022c3ff8415044216a43c290570c96430c32e87470e8a06a2047c053024a41ac00a92791341014e6608053068e21343ff87850f3e046203cc57b1445014e0478cd500a601144e889bf07ae05040a684950d19014e047813300f217ec02984331f5a312c76881d580c233ea03cccf3068e086c75f834722f60754047807906924324598911918b10d2610d917b0866152c1d99017189e2cc462a85910c8101e61a3917b04360754047879f0f121e143fb87ff0a86149c2d4834900f22d521a4c64f0bd24ba42a9434780a6339a0eac08f19aa3b4466a8053011e0754047813300a610cc1d78fad1a05075668e90f919f5014e66083470876014c23187ff0f0a201c7b081d519aa023c3cf84330d160d2467481371f450d26345805b08761754648869b069233c2345c033245a16f48eb8ce88b7b075c5a2434783aa10ec02984630ffe1e1466a825319821e7c3458cea80a733cc047834700a6016c7dd825303c6075c9a98ebe868f014c19bd30d19d5014e0298b592066353a029c5bd03aa3354129808f1cf21a741e8803316a6315c19b8053068e34e234ed03316891a6e7db8b308b7b1a6c1298b45005e312481885bc8d37075473c8cd48d1b33d47d38cf083ab023c768808f02f613f434681d519d51a360478fa516891a1668e930d16f90ebe04792d51e7a0eba198c5ef24760cc21d7d06b002a009c10a85ef075d16f60308d1c875f45442de8fb28737187431086ef0cb5023e0478cee838f42b400a821b0bde0ebc863408f811e3f7c0e3408f811e33aa1ccc56519a9071e04781c719aa0e64047839b198e10bc9e18ac327cd0e6e21d8cd521d6200419c8565011e4bec23d8feb19d50e666738ceb198210ec87588030eea201c7b088010f3a0ce42b283a709c2044c03f850d07322d1467989ff03ae17fc002806304c605fc8e64399a5b610ec87588010672159497d847b079e044c3ce8b4519ea) (ReplayFast.packedGroup 6 0x11de0028cec88db00145ea4469880240147e5826b1d250726018902303910fee21e844119490f560188405090e29ba0e4c64f085a17a411b820f1f1e401c5028279039206d41ea873f0c8508fe11f837f04f10fd6072916c854703dc9b3859103fe0a8a077c801067203ba1f9c6f914690fb6090811718bd0f66216828b0d2e167450643d7a6da31321e9c213099d0f4621a821507a2049404843d1886a19fa1dfc56125e90cc609983308763087491d4331886208548358015066106e60a481b8875f049c16241c7824a071a1d3c13120d10e760a491ea8677047491887810efe3d840c4836d1f410cde80c866f09f619a42d242e385c62c8a0ccc2c1033102c68558416804b009423b80b085c7075c5ff426d969204845a741cf8af2073a115c0e3189d07e61028af283cf15ec70641af83fe06a62c89094834b0474697419f8236344a0c1c11d023638e20a8c1211a11046624290e682171b3c2ca86028203404438a834281ef10c432685e681df155c28440e989c24cc2029c5ed0cc1001602980051799034e2f780b98426476a045c42d05c501fe5df8fb71775017e59680e31789011e86b8c48808b08ac3d08150807f2e440718c96801f067c6604005800a01141f9885309fa00a401f83f108760e9c90e8f87222620043ff880303a607642d687f50eea4574007805e808b0114002804700fe33d40458cef21ba07fc2168853023233a408a811b19aa3f0c660408b805227fc673407f80fe01140028853005200fc1f8843b243a1ffc40187f50eea457402f849519de043404581e90236043c24b408b8916033466a857b15f6135413681ac80ff11a40228005005227fc429810d21ba07fc0238dcd23a210ac2fa91251f0e444c0e981d90b52060c63c8459049614fc1fd864b228a06d40f385792389011619b8005968a0114002804707e2101403f8cf50c9e287a03fccf308d203bc0228005109a20043ff87850f3a01fc029843b040e038c27e8c4919d2034c9478cd510d2330203fc005008a101407783f1087649f466a8fe313ba09bc50f4005808a03bc23480b9168a339c42687ff0f0a00c420281ff008e0f441028201000a33cc21685e914de3f24803848719d233041f690a902163122002c84d10021e743bd83f108760e9c08b84e100fe4d9400080050116464407b85ad0d5e0cec1ce40b988d203bc0228b4501d217a405c40e9880a17dc05cc4fd07e210ec4268af324fa20043ff810d024233543bd87850e12312488e90c30442050467480e9017103be0228b4500d73edc677404588760f44234804519d6330c0fc80ef0bb601ac66a40ef808a11a421d8ceb198607e4327802d08da07fc08083b107e903462bf9186808b040423481a5075e11b46758ce708760fc40168f5d256a1b5c0ff884d10021dec2f4820119d2011406881a916f2092c8ac91db16b1011642687ff0fea1e1440387fd100201ec1f883a7008a447486185270442095c2e180ef0ac6141c39d40ef83fe497c8ed81af01de352a1d7c469034a04041df81ff19d60ebc95a859119ee193488a43af83fe336432683d31b9a33e42ed812119aa1b641d78c7887a700b40ff82010dae0ec46ed811d07b233521dfc83902020fc421d8de516ea37b41df884d24fa2bcc3ff8cd5021a045c3c2838f0afe351c788814102aa430c63e41a5887606942408cc319e506961f8843b0a2237246f493bf03490efe6f28dd702422bca080c46902020efc0fc864f086240d423643bf8202094c234843b198621343038b750ffe01143c2846d240a4a3c7b68d4721da33520fcd3451bd10406673846903f211fc236810107a633aa080c201109a1ffc3fa8785100e1ff421883f107a2375c5b983bf256a040436183b318f6343c88e83d72186149c29782570b861cea23fc46d03fe4d9c6f683d319b111b61f8843b08d9111e2bc93d483f311a41f884470e46197442687ff0fea11fc6f481b11072447429381ff044217d42d481f927064f8a223c43b08fe37a46e88e09036214442bc86d9088e473c086847b0d3111fe1f8843b19864e44236d3bf1cf911a60238cf487ab08dc9f0852d27c5073e3788afa81a712f400d81cf262a12aa035c64f046e083c7c793e104f207241bf83970fc2190c22a8ef0808f2c6402392dd1891011e1f8911f10021dec4e88001010601ac66a9119008e110c7db8b44808f0fc488f88010ef62744000808300d6335422183f1223e20043bd89d10002020c0358cd5023643f4086843b1cfa07fc3ff87f507aa201c3fe87ed008e446458c862509ee33ac1dd83bd0362153c2cc83bf07a615542bc84990d8633e49928d1480d70fc488f88010ef6274400080830ffe1fd41ea843b1cfa00dc88c8b1900a60e9c03580d307ea11a425e8b4488d3048412987ed163201ec1f8843b074e181c9eb83bb077a11a423f850309fe164c87780f18bca08243d787ca81a70e9c21d805307e22c6488c89d10002447c3ff87f507aa01ac73e88010ef611b406980f118921c245bc936516b205545b88201108a2dca078cb7d0e123212069cce708762c6488c83f113a2000473e846d00a6447c400877b074e1ffc3fa83d500d6154c0d882010b3e034c5bc8b7322b2365c5ac40d388762c6488c83f113a2000488f88010fda0ef42c985990ffe1fd41ea83bb08d20e9c029806b02f6)) (q (ReplayFast.packedGroup 6 0x13e416c431580aa3d9a186c4950a6d0b7e1ff89ca856b3fc411fc213085a215492f80150791072689583ff002232b20dfc4410f0a1fe44e980c48333045c1f141118242342a079c3fd1699023e21e8510801f3d8c0074067934e028201ac4e50741003e624830d006a11dc0078d9b05be0ecc0b8802f032a1104047917b07ee271c3ff878500ce00049568f5d0b2211ec07b8545073e03cc0a181491a9903ce20182b4801f0c34047847705be00bc8bd804f001e42ec1fb8441076a10d407989c7101217c40cc821d022227c20ccc1991bf2146c6ed41998aca4afc6a2839d1a9903ce6e683f7257e350a007c30d0882023c23b85e905be10d4589802f22f611440df84b7138e1ffc40487850ff217c40078df90abe0dca007c08f08820b7c21a89c7101217c43ff80ed0bf61894007830d0aca1fe43c282df086a06fc23b85e9162600bc8bd845106e5023e23b82df006a023c0798fb718f903ce0cc8c7c811f11dc16f8035011e366c1d98fb702e236142f4843516263edc1d9802f032a366c26e917b009e03cc1f48f13092a33ec6a38de70abe0fb441685f10a1e3422079c5e9086a2c4c7db83b3005e366c22084dd1a8e050c0e488010ffe1e743c290ed00164f6c07941c993ce119c2af8e4f08061934541408f806a11dc16f8199086a00bc027808f043a06fc4f890bb022317a45898451066e44243108425062a13ec23a83e70c6e4f3a047c03508ee0b7c0e481990bd210d458984dd22f6013c11f81112176023c1f48f13092a11fc6b58a691c85023e04784f71ad64afc72144f7901217c43ff81490abe21b40c68d6106c6355211fc03508ee0b7c0e481990bd210d458984dd009e12dc11f83e91e2612546f3847f88820fb441488052436379211fc2df086a12dc01a8477039206648bd808f101217c46f28de71bae08fc6e443ed888205242af8538811f432c0474373888213740a480c50a76088438290d10c9a17220ccc5e9086a2c4c1f6819906e5072685d802f09ee27c4086937308fe32fc0cc8da9039236b227bc37308ff17a421a8b131b0a0fb6855928a85bf11dc01a83ed08fe0b7c27b8d9b18ca141e62e83f7021e2ac4151877b1002279c64444f7976a11fe1f683b308fd135621885e909ed11fe23f82df08ee0fb46cd84d5086217a427b83f70882141c0a1810f22ca0a8c2dc883c8a0f11046a28d4d023605248b2926289ab11fc16f847707da366c01a8cbf086217a426a84f78df20aea26acd8b1b0604547e0915688ff0fb41d9847e895715e4886447f806a11dc1f68d9b05be05c45f683f71812052420189b685bf0b7c67543ed88ee42ec23f83ed006a31942558c8123021dec40083f715b112ae1f68bb488ff0fb416f8c7c87db11dc85d830d07da11fc603844107ee37e40a492630886459224bd2631bf111fe1f6830d08ee4fb4228840307ee432c3ff925d18110fb6186847705be42ec6f28451009e100c789849507da04743c68de687db1144614925d25fd0c3601a8cd485bf11dc201804f1e2610b484e84af20090926501923e848b17cc953423f8aca0e720eec5690abe397a0ccd373042a10d42f48feb01160f5442a90a9049209141e986e305be424400d861f15ee06648b341bf805e00820bcce17257e355a01ad033006902262208c48806b11dc0448431047e00d423b808902f242ec5da93bf037e133c63e83f7236e39f20dfc403009e3c4c24f827f094a0c342bd84310bd2193c7f181dd10ce08ec1bf81bf18c500d623b8089086208fc01a42bb805a11041fb849725464ab211fc1350af609fc28f403588ee02246cd8451009e05e415d80352176100c7898495047e0fb405cc0b9092d0fb69df8f9f131a02143bc8a451bce21b4505423f980611041fb84630ffe1fe45f08c0f08fe302205ccce7040233a201ac035083902266248089179a11dc027823f2176100c13f8f13092a129424f830d01720fb422083f7238e1ffc6a58df91bfe1fe423fc14d24410fb61fb91c710021dec8ac8cc08173100c2289207024e00b422085e907ee125c0ff92ad01720b142c88637221108fe0bc8cea81132f3423b8179047e12ac23f84d51902133c02783ed080609fc78984a5093e0c3401680890ef620041408c888957013c27b84d5080609fc78984a5093e0c3425545038402144227bc04f2176100c13f8f13094a127c18684f71c5a35a47218e49022a072227bcdd71a8e379c6f6812103911356228804f0bd2193c072840300ee3c4c09e81dd094a219c11d837f0c8e0d5c0d1423f979a11dc23f823f1891133e63d820118f108fe0278441080609fc78984a5093e0c3411f84ab8956120424b44ab888200b424b8cd91dde33a424cc121258108fe02784031e261294072864f1fc6219c1bf823f02ae06ac0ff855507ee3cea24bc02d145512066e682011bb511fe5e6847708a2013c0bc90bb080609fc78984a5093e0c3462793bf07423e7c6f280850ef6200452291e70ac6393a186c26b0c9a15fc7ba830d22190aee23b804f05750e86327820f27c23d1418442bb9f8a100c00a8fe31e260774252823b207d0ac66e582011bb1072622083a082f33edc23b8401009e20340e48477085a4274200804f1e264a2c2cd845104d617a425793c103c20a6414a82bb058212a405882b102f2069c09e86e30bd22c4c35f8213064d) (ReplayFast.packedGroup 6 0x946007825104f60d1c6878e03087e379c0168df9073b158c24c4347a56e33d213dc723108e1c64785924f0cca0bcc796827a84a31c8c128427d9bae379c6f283471805094600782511e160e2c1a4825104320e2c786827c84a30e74128800f108e00141d9842d10f62b4c2ce83c709920ffc26a8a3a873b003c179854d07390946007825105e6211c1d942518962084c007861b0d0e169435185890b0e0a5c14a82508963003c10c838b0c36406438c8ae10d0e12c2265c5630ac2403420584ca8ac300a40168b8b16be0d545cb45539a62045c668454f8ac615747214259939e284412c89f48a7314e4527454d8e3e1c6414a86650d45152e25984c907c114fe20a93a48a73284417e89fa89cb139469143a189fa0e82297c3f90c81060e0c18da288eb115c23a42398e4608e2296c44f0c5d0f469af83d0849b2124126434d884e0d321a5c45306950fee21d83fa87a717e41e94267886216fa0e0c2670381149e224883a8a3700a43b9450980fa1e3a0e4c1c92041141e1fb939e89ef003c82542a98e4638ba06bc2a901ad06ee20081ba89e3394c6b8886d194513965ea81171991029e0538d0e89af15ec0728f0f09b50106015804089ab158c2ae8e5288eb05847eb438387060e5407291a288e31aec338847508e2135a25bcc371c82023c72f44b190f648d413e40c38186129a255c4030955119e02784031dbd118611c8034837306e464e8da9028635aa0dcc1b918d6051463043e3809e100c135927e87bf114488541db941e076c8c2873714a908e62b482390aba36e21e2c33d0ac62fc2127c34f049d0f0624a878c867b0cf46694317862e157c54643b3949a29443928a4e85df284450382ef149d0e7650885c5149d0d265088a4d0e5a2942188c9db13ae27b2180c9a313620c044ce42f3949e29343998a1085e32a6c68a42ed959e2b141798ae280af055c02b4269942e09a450a8a1285d72b0456582eb15ad0a3e4fc83c105de0bf44fb425b8d1e3b9204ec25b013a0a3c56382f115a1096e1ac82ed013906de2af8b66814f157c2ab8d9e80af4ae402b8f12806b3f1c1e2400f88ee00d400787430bd200d4007843520864aac27684350691003e0028ced001e2d140db8035014e0ff412d9281004e0f8a12dc4352086137410e83a7140a0e741d986c3002227c408683df19dd06de0078b4519de00d42a580a726be0ff49b984352086114410e85e9036e119c12d88070a3213c43b4932119ce16a42d981d70bae19c42c886f50c41096e01a80a726e64d7c2c081b70a96003c0f1821d0bd2339c0eb8a890a7e092c00a93cf04b627c41888a8e814f00146768035086a029c28c84b70bd20d22151c02b136906de2b185651b21029e0078b45014e00d41518ebe814f00d40db80a719d600ac1f1cce7136a31220dbc3fd086a410c26e854b043606dc80b8a05021a164419b86c3024a0f7c6f28df90c8236221efccd5252631221d9c4350bd2115420b821d0c9e281437a852d0b660f7c8ea43a18aca370a1cec45126e60e82077c0ef22350d2e02a936309620f9a1a4c215218d0aee0b187170a99029e05380348547085401a41e58aca4c9a0dbc43500c5011e32c834a806b00146768bcd001e2d140238d9b08a2003c2f4803503c60a8c44181b705760ecc0f242bb83fe0ff421e846310021ffc3bd87851e56043415d839d15d20bec0eb91fd1396183c63e42fb9a861f9463c42bb840204546a141b787fa00a47408e7d087a06dc64142a3801e011c01a81e307fa366c22885e911060a8c32682fb03fe0aec37c84d51b7a141c644880118ca34cc1678c82857707fc21884cf05761bcc967841c85f70ff401483e31cfa10f41d98c8285470ff421889e1073a0a146a18c79022a0f8c4f19072850b075c4e740f79b9e0804687403588a203dc0ff87c70c9e10c49f082fb006903de22885e90c9e0c547b487790ef61e144008285076603dc9b082210c8a16cc23040f787fa320c69980f719110a1614283151b3631f46a387e506910a1618a87c70c9e0ff46cd8451086217a41da82a303fe281480b86f30b22169414290730b0a1fac322878504424d841eb42a3862a1f1c1fe8d9b1ed20f8c3bd8c5d18f6200408a82a319120ecc6998c82877f052408d83be88c3114421885e920863b142ce8f8081ef03dc2ce859b1f024aba023c00f168a33bc0238bcc85bf078c0eb83fd05bd0c4e65383130ffd02c6781858c808f001467680471106339c8fe8c48808f011c22880290c9e0c54230843d0aae0ff488d8f3910021ffc40181ff0ef61e143ba858d01624d8484291b4816317a463e8c5d085a02c480b4461808e33c49bb83fd062a00a40db8441220211440e484a11b0a37b42ba856322ea3c7c96041b7839231f2023c3f9008e06dc21e910111061394624439d98f647f467c41b7801e220c0f281e308c207fc228839d0e1e06dc317439d87f23d2c1ce84e587f200a4220847f9e3647fc90f82b2873b31e46448c6503ae158c1ce446187c631220f2cdcf23fa320a023c3f90052011c678843d0aae446c88087ff10061e143ba83151892329c15991b4808f11442f4864f001e0c540238441243e4d8411086450b6e0f8c0ff81e487c700e41fc802920ba4d44763404787f23d2c0238c64879310f47908460873b15d44e6437389c20f8a16cc42d0162))) (q (q (ReplayFast.packedGroup 6 0x15741408c24844f003c05b803f033e347c38384310e46089c10d886b19b608b4684836703ce05047a881b8845b086c1d88137020f440c08342278e0e15743918bbb17e605245108c1d06ce089c0f3884708122a020f3ca8704922b920d4c0950862003c02f88570a5d067e05b87230b0205fe2ae8a3a81572c34113871f203a211c38c8f0b06ce0d741ab8ad50d4a28dc542814502fe0b5c0028a590fae12ec263822f16023c6457c403f887a157405b800f0156067c0d4803f1a0a001423281af19f900fe0168095087a157400780e3007e4b7466a81ed08ca079c08d81af045a2e32140c465035f114c02a8707087a157414e403f805a10f40d781e72582046c01f822d95d614ba0d7c02d16da0fe411681af255906a60cf80ab087a157400781a91c2a1c1c00284651c1e1ffc02a8453050106a621e855d016e1c8c00780e31a3e1c1c96e8cd508ca20043ff877b0ff20bbc17f805508a60ab40d491e885ff38ac5c9811b1e550bbe96e8431001e086443582ef16190a763ff8281855a47a43fc81a9844216a443b919307cd067e0558431087a157405b8723001e067c38381a908ca20043bd839303fe21ac5284259887a157423287ff0ff21e1400287070e464f140a4814700862a1c062853b0a7a280c91f822909c6126c572881906d61f420f3c219005a11949608801021a1fb40f341a9835202aa111c14920ed06a621e855d016e28846c28465101217c462783bf1a11067e0078d1f1a0a00b421e855d001e06a423292c1100204343bd87ed072607fc0cf81e7a1b6492408341a9805a31d452281ff07ee06a495641518ef6455a055c55d016e1c8c007858101561c1c07bcb0d108e3c2c2a68a36815710f42ae80b7001e03dc0f3802d02a238840558d9882a300b421e855d19ca4b040c1811d021e05420f3cdab1c2a391c071811d172e00a49604151a2a635ea07bc0b7001e03dc00783f719ca3d2c69840f7887a36ac64f8e4723ce052408e9164816f02dc07b82230f4a2f6407b81510446003c0f383eb016e343c2778d010402001412c843f083a114c2888e3c84b33c2472e422382a202dc111833117b1088e05b80f7001e0964687822306ca08040028de707261e043bd8f611002097c110929722723972111cd0f053a088c14082ff01c6373a17fc3eb17090a061fc911f10020c343bd81151e550966510815181ee09643d280b717b2003c07b80b704b205440aa82811a1e0bfc97683eb1c3e08040028a6d1ca620d45d142ff805a158c3668121073a102c806428181ee365c12c41518f4a30a4721827d1a1e05441408e1324523c0c17f42818f4a30a407193bd1a81096605b80f7001e0a0412c835507a230e21aac2591a6e0f446878eb517d213841aa429d87d6384a12ccd0f01023ad414e83650402001404387810ef63d84400825f04420bfc12c87972272394a17fce4d24f6390a14ecd0f053a088c17f83eb1c3d0c361f58d5a85ff10fc016839c853b020475a8d0f1c26390c07186cd09950a0605b828126be2f62140c0b71a360a0421f89c710021dec696915919990a060078d3684b30a04734422387d638920afc40723922bd480e88471e1629ca05bc3470e0e03dc391800f0aba0964111836f0e3e407438c924f053a0cbc0af866d0d4a21dc253857b016d0ab622980550aba112438388070ffe47a442587f90b523ee41f384110619088e17f8259068e03dc391800f06de1c7c80e93dd1e16493c156815f10ee0de42ae8707000a47745cc88070ffa48cc9418b8c816f1c8c1138ad5157a2a14580836506d2088c05b876486f3112401583f9255a164429f884286df4adc1a3434b800a2dda17fc0f70e46003c17f871f249e057c43b8307800a378a17fc34701ee15743838b0d000a4774177cde323d216a41a542ad8e3e493c1bc427b860e0bfc39c425981ee0fac67342518402344a116c3f91e75077e100825881ef0f440ef8c09045a09440ef800f1c06373c64182251bce288468780f706ca09666da8392844f2c344238ade83bf003c116872304a20964383843d0aba05ec13d82ad176a077c1128465000a201c3ff8c0510961fe411342ad887a157423288010ef60ab463e83930bde07fc91d84ce855b10f42ae84650ffe1fe43c28807109620043bd80050e0e10c4391800f03be089474e886f1f7200040ff85dd247618747cf82b10b22149c1f492ac84f70964383855d08621c8c6e48bff18f200b413d8a4484b315746e98c0d1bd6321c0168a4503fe080494d8de084a3003c12882591c0610fc6048df9005a158c960839d022e343c13e8d4c84b3094421e855d04b22ed4640802d25820e7408b8c7b04fa317212cc22d0e460d1c383843d0aba05ec00781df08ca201c3ff884b0ff2339c11280050aba33b4113c4030a4d077e51d8a510e3e40744238f0b249e102419781df14220bbc4fa89bd139e0964156836f044e053c2d34347801e33d2128cde7001e3934116854f1bd611943ff87f90f0a0944400427d842617bc69d42518672372413e8c7d217e20740a088451a8d08b61e8822d04a230242ae800f181a1c1c2188723068e421a13dc1ff10d6421a116c00f04a210c413d822d005a380c42b929c845b10c41fb822d1a6509ee13d8de6868f4f7438c8f0b26fd09ee6f5870704f62942128c00f04a209ec60492b71819) (ReplayFast.packedGroup 6 0x45cc1da807f00fa3edc018846703a20a6c61e85df089a0894006825d0f721eec295841280d700146768205006210f423381d100d611945138801100e1ffc000877b1ec21e140438263021a0d6467b87090afe3c440a08097189101ae2ab806a81e73edc6294051844603cc0e7800500a22cbc1768c3680a30014450843d063a3354593855f23ca28ec3ff85790f0a30bc936829d26ea2ef461a8051183d0c7645088a3087a0ffc1768b210abe479451d88010ffe15e43fc8b2909be0a748c49217165a177458d8451029206fa171c55f0645073e0798005044610f40e782e319aa2e840ee8029144d0b8e11180f3039e081421e83ff143e0ff45b7855f24fa289c5d480272005073e1028005087a073c66a855f24fa289c51d80290af22e620e7c20513d20ffc10f82ed05c62aac2bc81cf0de2164451d810d063a44342af93d316d90b8e21e8b6124fa2de20dbc557036d03ce0798c0f01e6088c5ab843d06dd03ce111837903c615fc00280f309161e2c10f8c011f362a2a079c005087a03cc1f4846310021dec17182051ed22dda171c1e3185e0b8c4d5437984460de4245878b06fb087c60089e886f30ffc2bf81e306f20db69c9836d15290de62ab85bd153103ce21e800506f200142ab80f315cd0de65cc8c2f06df08149a3436d87fa2d3a1b5c3fd16750da62be8135071e032c822878a86cf1304898841521390d9636f910c86370484755831a819715f437880ca86bb19a49d441c593fa0712113c45300aa2abc9b18473095212bc2c2822706090d56217909d251611a49e5430d885e1004019827f057d03e62028feb1d9e00cc02487a927423a4c8bf81c301f24faa17fc63d07cd0bbe0eb81e3139d0a762ef88a31b39092e2308a3a80a317d4222824b107e006c0288ec925ee3df2117d1d3051201d2111cd0104460a741178e4b06aa2eaa117c29d044608bc17f429d8446078c117828107fe0c3454a4223800a088c1ae836505de0a721b2cd35000a0d741b283a3080646921b2cc310ff638f21aec22306ba21fc140435d84460d74700429b880a11442fa827f07be3d6c14d8f7686bb00c438480e5080a320c140846703a2013c6048e050b5e15fc701845104d63c4c13f8f5b03c2127c25286a1072a0f6c386875e8447088c69a435580c200ac4da8cb485ff0e8c0f1822d1539088e11182ef8746290c116c5971bcd088e111822d03c608bc4e742d787fe39dc81693630b0a3fb2117c0db16f508b666a84051fd63edc019822d045e15947db8df8845f45cc2028e770b223edc7f5842f26e217dc13f85850b1208bc9888abf095e07fc83793c0845b00141168e530092159403884c11475096625484af14b1088e69a800504460b5c1778c2904b24ebc59542ef840a1fec71e8b9523fa3ae497e8c9c85af088c00282d7185230c41fb8403143d0b5e11187fb1a350ab620186f109560e241be83de8447001411182ad05de0b5c17f83ff143e0ff459e851317590b5e102835507fe114c89c936305ae3af45b48bad155610fc93e8ba286ab2e6c3008e5c866326bc55542ad8446001417782ad05fe0ffc50f830d87fa2dea17fcb9b23fa3292177c00518622cac176c3ff1fc90ab622c8223000a0ab416bc20503ae0ff475c92bb1d8d0ab64418b9a844700c47db8d8b181237e4102856504450a7643f8e5a850300146924259985201845e04249844a05aa117ccb71cd2110453493750b1635fa116ccd507f600147298e5b194a4dd46878a69012635ca113c42509521d5c35c8471082d088e08e923124fa1e043bd840b081a3d24400919b21f5087628082bc81ef10b4805403f801e1c8c01f8f0b06dd035e1ea90a9011500fe002800f0aba0d1c383803f0e4603da01fc03f085a1c8c06b8a51108e0bca06bc54d1df6133425f84c9043a12cc5668a5b15fe2bd491a8b03154a017406b421d897e13241e341ed8aa62f720f3c11b0351067e015819e835300b40f6419f87f24ab20bfd3ad22ad057e21886f904324ba497785c0807f00fc678410787ee2b9a055c4950b520f9201fc03f02be0db405582530aba02dc3918a3b0b021d0c083417da7ba1c6435d841682bf02dc66a4145900e1ffc42587f90a4d02ae01f80b701563354129836d0e462884083c39f142102ae05b8723001e160466a91e501562004383877b1a3e2f748c08d30807f02dc391800f007e067c218814502be33540bf8707020e05f20bfc00f1a0905f667c839f0a8a2b9438f901d27ba3c2c14a8619219e089a0afc723001e306c5f787070156057c21e855d000a11940d78c1282bf2fbc1118bb6828b051486480b7007e067c0bf814519aa038c0be81a925ba079c007870701c610f42ae872308ca06bc0af41e7887a15741408c1e82fb436c2c8852f163905160cf8431016e1c8c007821d22f6086c435822d0e0e3354083822f06ce079c572814502922a9c52d817d14f204b4622422f84b23132116d17b087a157467284650ffe1e1462c926d16a908760cf803f016e003c5ee8a2119aa083c10e422786ce0bb2055c55d0e4602aa10ec4310e461c1c2ae800f10d610f423288070ffa09645dc836714ba1ce20bfc19f007e02dc391800f1a3e1c1c1138c111b2605fc083839f0a8a2b9480e840915024be40a28d54820f0ec409b821d020d089e007803f1a3e089c96e90c9087a)) (q (ReplayFast.packedGroup 6 0x26e225855b09be470c04d881b0bbe4eca04dc14909be470c08f881b10461e143fc93b30be241ec0a3809b0a7617840c6804322960d041b0401980a2005c68382230032033a077d11b10023cdc19c855709be1434077810d08f615441e781ff0f9903e60ff91be803300cc2bf801901f2400c6e640f9887a001470b848b24b6073c1e740198aae02bc07c801880ff19bc37e401987fe40b42178e77091e089c0568b3700fa0ffc8168e770aae137c2bf8019171201fc0f18fed153216cc2e68b06819f033c11180171b922dc421e9318819f088c00b8d0700a215fc43f8fa5019d03b61f883f71c1d033e00280cb1c2d02b61aa802f0afe03948c6840527424c4c026902f0185014600b8bcf01da088c02880171a0e02b405780cf0de215e409b842b09160ffc8018aab02ce004423c841f1d820f847e784a507b61d841c480ea826f10f40c3855f1475033e06780d907fe000c7f28b8281b30ffc7f28b62819f036421e8003019d03666c98d9516c600b41fc8136815b03b41118017015a07547db8cff19ae000e08e855f087a49f496080f50bfe000a056c0ad02e200c47db9005062e03620c3ccc31b2505c621e8cc319f502b6002843d19aa322c0a480ad1f6e385c08e916523cd04de2cb92b281db014400b8d0706d2005c1118cff1a0e15fc06540cf99863842065c557147502be0028cfc815b001421e8cc31c1d029620a841f0571014600b8bff1b8e0c7a00bc051030e34740288017030e0a1200cc9711e09005e0c3820300a2088c00b801908663e948f88fa327ce043409b81ff014a001445088a3015a157c8f2880710123d842f8818b08a638ac2878d66815b10f465f8dab09ce4c8c3d54019802e061c10180510446006421e8cd50abe300c9df8a2680330df47b180ca802f02b40178203245a080c0568fa5030e01440b88005015a080c7d2818700a2088c07680171b5a32841328e50802f00bc91584ef025a07c400b8fa5003232cc0bb8357069e0d4c87b81fd015e033c3748a410d121d6200cc005005e48ac277812d01da10cc97c870305ca0b840f98019015e105c22d85790389098e85f85330a110716017812d09de10cc29186e908060e8c338858f0b6a0f7484881c500e903b62fa92ab1a2d02b60c3820309fa014413182ad06fa27a4174817101da13bc09781f1086e0b742d589ad140e02bc0568177065e0d4c1698f5518da1f6c372867310e6297c527417182e206e44de42ad86fa0ab4065cded026a15f4378838f01961d7480e80c906510ab61be80051bda0ab468b4263840a300a0c3c06104c6315c13182c104c6382411182630406061c0e184030af2041c2af8d8c84cb157c13241879c123e9421e83f7181600b42888f5d1ebe061a175c2250a0d0b8e01c93c4853b00145de420380a2080c14e8d1c85470ff49e3429d840634bc030820304460a741718c570aae0a8c0a4900116a50a8e1518b6a85c7080c0d8829d0446080c0e18403087a271c3ff8ce324ba11442ab8d3904cb09948ee429d80c2080c14e8c5705830a8c5a9429d8406088c0e184030aae38242bf8106840701441318de50446098c028820305820a148f387ff000a00bc26f829d012a228c4509199217a0b8a14ecc7d23ce1ffc26f843d0a120a746f5840323ce1ffc228925d1b090a76002843d19aa0a74173d3751bb10b06111826300a2080c160828583c60a145ba42e39c7e3d8c64c42c19146228406a802f23da155c51d83a3148617f4527857f0dfd0abe21e8f94853b3354002809318fe00145348d48853700146ec42958dfe293a061c4db01861362131c051261d030e23780c28407080c0288263060d0a260028c2484c7080c12bc7fb08d9080e12b820300a2096e20183a31d05095e0288cea8407014498780511806088c028843d0406155c6f24203944e00a45ba41ef88a249720e1c0051a4d04c62ab855f1b7501460288cf281f30ff403fc3ff0afe2b9a028c07f1f6e080c03f8051044600cc21784051fd603e42438e77057e11ec2c480c3026233548f2800510021ffc19c81c31bde47944008f37067200142af81ee838708440498551021a3a1c27841318066101473b8ed501f23fac767935701ca463409893a11fee0a240e18ed70096078414a82c11e820b9c5ad8d150e3a0bac5728a810a6a2b72101c05106aa01fa0e7c1330aa207fc1f483c308c61e9c0e7407f80fe00141778b7683df01ac6ec41eb800a37ba001c003000e035203fc0510066400c03f41cf879e3ea4290407f80a2088c767810d07fe40b423d8ea900fd02ee10180ba80ff078c1b6402580aa114c019842f0f4a3afc89c886103de056c0f58025082d01ae3ea87710ce9014603f846d00a200c4801806b00fe301a035c07f00d6014411184fd200a00c417180d986ce28ea03fc00519da01440189003044601ac6778205087a49f466a406b8446014403f806b08d901fe8b9806b00b610f4072807f08ca1ffc3c280d90406300460781cf17690366018846703a210f423288071ec2097413183330ffe1fe40728fb702f6016c12b80d9180d095e2bf8bde81b3296455b82af043e0ba41b88a970fc64a543ca80d880ff00c423380e51f6e1004035843d0aaa155c4dd8c3f00fe0a541ca89fd0d42127c26d87610ebe407c13f825a839f0e3c2bf8adf14b2095c54b80c480ff) (ReplayFast.packedGroup 6 0x1da052c43b237101de002804900ee2f3c43f8dca80ef012467d8019030e012403b80a901da029406f40ed87ee31e40168e8123a217bc0e740df831a195a054c077005a00640c3804901da02a43c5847b07763b0c40191c7028d02a6016800519160ac47404077809201dc0168019030e02a432b86ef0bde084c1fb8c79238e110440092ad0ef6164404186211b9a045c8ca8d42815301240578019029a061a03bc04919f200b41fb8c791d02471c240880102420542021c43d0085012603b8fa5179a33ac05481a1048e0124222906100ee00640ea81a120c2012422287e900ee06fc06f41d5a272114c1218187083a3d342be86ed09da0e543908850834333ac03b81a11f4a2f320e2d15f2091068603b80a9038a17bc0d08019030e029401683f7039e321c2678d5e839f00b42208e81255a07fc2c884f6838b02a42f78077000a00b40e281ff056213dc16783f70b220fec95641c5800a00b45158c7e8153068405440a58afa100c21886ed026a18ac05293871ce106fe00c813507ea061a0d0c01900ee003c23b8187031b3e940a6821f0afa11442fa8123080609fc252826b240e3dd431a863703ee005423381e10592135c36e875a80ef01dc43f847680ef01dc00c818d2272068400781708343195c31b840326c50636183807700c2003c0b88476831742ec61440b98882479c26f85090ffd01de6758cef179a01dc00780b91892110423b90bb0806271c3ff8cf1209e062c660414b9d1242fa05cc0b91891037e00282b10a2101de1d180190cae061c002857f00ee05346f9814b038501de06f8077072642ec3c0877b1e9220048f38d0f1d5a34d2054c657003102261008d5e80ef0a6c00280a908da070c185802d0112289a038c07100ee01340f0418b908a0ebc0698157083e48dc90341878cba003c32d4179a65e00620b8d06101ca00642019139155e4d8c03b86b5229e127c252865b0d42199c2bf84b4829b013c2018f13094a09ac7ba857f093e1144760827f01ca1b7c0c286a103c201da0a5c597147202262cb821d0c1100660448477003242ec01f8cf08113022467941458ac6157473340d986322204208881508bd022600c80d901123e9439183cd0dfe3b3c1aa8405231a39dc91a81451e520bca0a2c4051cee1c8c8c6923501ca13640a28ae106ee06aa0a2cecf033a3afc1e68feb080a4634247848726262924582834518d90226673801901b200c438484051f6e02245da8c070882158c364828724f600140ff8c010ffe301485d8c09028a137c07a827f08a217d40df810d057e05348b18be0826f110421e8bc0811303647db84050e120064677820501120a1a06cc137003203647d2802f23da1c8c154829481b321fc06c4137826e340c09b8cfb026e2f3c00c8f6f26b200b41fb8f591d86200c69982732176051e0028c8a826f33cc09b8cea828b46c46048c0d0aba08940a28464826f096c12b4129800a3142083c0051a51036698781c280330064067d0bb08ed032e1c3837b0541006600583d10031010e2208e0a8033002c00c804319ed014681c82c480871c24007804308da003c22d808b0b3a166c21683d51f6e00140d086710bd6139436d861f03fe021c3bc877b09e220048f38df080871014072857f006229bc045859d0b360f5438493c1009e4a341f29207094a12b421086710db61d843ab81c11eea40746a9401999ee0064005804301ca15fc02892e5019e11ec5e9800f236216441fb83b91d86200c4e340518afe2f4c5ec8403020e155c603404380160064072857f0086014421886ed25ca1644067847b090a12342f5861f03fe0af467d405199f615fc680840307ee2b9c2ab8cfe8087002c2bf800f00a2002c00c80e50afe003c0bd80cb09fa10c437692e5025203642c880cf08f6121424685eb0c3e07fc15e8e4d131a021c3c087790ef63d843c288011a3e477488f8137058e35ac2b582251d3a42fc0a5883104be48bc02183350fdd04de62780870ef21e143c0884b044a42fc8fa85310b9a18ca067c6ed0862100c28e84db083e13ac34f92070b0a124a065c57f0032002c0678de701963792088c1111c5a04546b4411182423c9a067c403001e044421f80cf087e100c08385110aae1202088cd37087a041c2888557040238e206cc40322724d8c75e92d280a30e3c37787610eba1a7c80e821320b6186a00cc01900a2001461b40518016003c0028e41096e3b8c7328cd9223e09f451088011aee463c72c4019860e002c00c86ef0afe0e3c3b086a10d3e003c3ae901d0fd246f408689f308d90066183801908da15fc00787e907ee0b5200cc0af08da003c3f4802d000a00640288557019f140c687405182224b0200cc5031c61002e00b800b1a0500360028033200633f2005c00b00a2033c00b800505ae33f2005c051019e006400b82230016001401990031f6e496c6458cd517024f22005c01719fe005c62580cf00a2088c00b801900160ffc816847b1cee164406c84df062e00347678ebf021a07fc852850b157e00e440d81ef1711003606780510446005c04d830d001a33e206cc0d9062e0ffc816847b1cee16441868d9901f32afc07c8ea8801700146458cd5013633e404981791aae0fa4961902d00161502067c01719f6018411180170032335c1578c4a801b4f1400684df0aae01f47828a6925a1)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1202cc10100b103b601b912a81ab052406a80ec82b70ffc0ad40d9824e0e2c10582dd01b20c94348816282cb155c5a841638df617e40e2415b8bde0b741d781fb083e06d416c41598bde3f3206ac62901890116675804501aa212423b414f8aae3382089c42d2315042e7548c5481ab3f7c06a8bcc820f0ffc9d140d581aa217c400877b1e56048467440d588ee03540838113176210fc01c8bcb24364f1440387ff10961e1404b814117b2177c2fd843f0c4a0ffc7cb810b1fc9044e21f8029016a311c01c843f0bf618941ff820b07fa46ac7f28c2b044219540e8838d04e9041e06a8477020e2ec41ff814f007218945fd856507fa4f1450f8a1b1882042e2b98654820f0354014843f020e02d46234107805210fc05a802907fa11fa06cc1270655035608985df08ee18941ff8059020e03545e083fd0416155c88d8159178e15fc49e80d881ab177c2fd862517b201f406a83fd01b23e744a341078c4a11dc02c83ff02b6315403d85df071605ec17486250aae03548f388011e6e0ff4085810680b30ffc227912b094215d4909801100b23aec2dd83cb0cd610647df854902c61c6c87990f51da5056e0bd80a882b3201c42588011e6e0ce42ef85591f6a3ee423d859104423f42089c47707fe044c6058bb5029f10fc01c885f0ffe17bc15a411387fe05ec21f8625022608640a7921d10021dec2c68c450bde0b741d781fb083e48220a7c15b07fe10b40a785ef05560564702415b885a07220a7c43f23ce1ffc3c28e97044217bc11f411398ae10fc90f8039012e050474b822107fe18940898e01089e12842ba92091e8e358a089c039087e487c0148557056e29140ff8d4f00524b04086867718ad041e2fd83ab0752251c49f89230caa1d34391894d051a1b1c77e40b18162217a022cceb008a041c0898165029e3394933815b1a6d05960898045000a05c40b2415ba1fe1dec40083fd24c5044e02283150225048e103804a822733ac0228171020e056c0918cd5000a0e640bc8113219200145f28c3109c2480c40083391a7e03a42868c37183e1b0c7ea4179a192001461881691d95048e26f8cd5000a0e6422c81231d96050408980f52192001461b83fd0ca20f2438283088227044c664412399aa00149478c05024633a207ac6c901e905c6022810700ee33520adc107062a003c66a800500ee43246194107849a041a0a7d0c917b9027e11a91f70036027a083c849020d053621e855725290386217842516223b5c1e7404599d60114624403f9a2a00fc687404582ae05340148039088205ec1fe9223235601143ff91ff0f0a074c0ec8097029e03820acc3fd005211042b183130fe50116014803908820ff491191ab10021ffc78d91ff0ef61e140e9858d012e0cfc059804482af3f7c5e640d98aae446c49f80d882030ffc13584510aea128490982bb0b6643d408084d2815300a401c844107fa488c61580a91e3505367ef814d179a055c014803908820ff491191ab18561ffc78d81d903a61e1404b833f01661ec20abc4410f6905367ef814d176a055c2c6414d829a2f1403b8c74829b05345d98077197d053627e814d05d22ed46378158829b13f40ad814d251e31ba0adc14d02b33cac0abc77b1002480c632414da51e2ee203fc42f07fe39dc816835d0d263fb40a6807e82a30ffc8958e772426016475d414d87fe40b473b842f242614649c04147801e338a07ecc73001e31d2031c20d27c2018c07e848882471594901880106723cdc324406788a6015425284a100cd045e0e8915a81db137c9d940df874e10d40e3906881b3462440040d398fa217c40087ff0ef61e142c693611a8e088406940d7a44631f2061c7850ffe217a056c3fd01b102a618787fe813b1b44737408b86063caa03bd0ff0ef60a92038c435042617bc2a386210dde061a00fc1870b02092a00cc019030e007c03b86570dde0124216838f006201c423b4077803e00640c3814d08ed01c60278401212e08bc94586130b3615fc85d8467064e39d480e845d2621007e00f87090091007e0248fb7009201c4200801f19f200c400c818700ee195c21690972516184c2cd860b0c220f642bf8467217639d404e40778032061c0248071001e1004135804f08a23c4c2528f750062119c2bf80e51eb618dc31a835503c21a8426d875b091e2f9c5b24071803e02ba026c44f0845012e41084110635007e0248fb7080a00c400c8187009621fc23390bb0152003c0458a6f01ae06ec1ec86130c224a3423d9311095a01340388c211a1e3aa40868a6720de007c82440718afe01da026cce90afe0804038804d0f761dec9148cee8153012402584050032061c32b826b024611442528f5b1eea18dc2288f5b080a09ac7db887f0062119c2bf80e5043e078435084db030a123c5f38bf4813b4c44256807780e20e540e089de80e31d6c80e809c80970064024804b00e2022c3098ebf08d901c60258019030e15fc0248fb7080a0394018865708da10bc73b80ad00e23afc28c86170e1e0e54428404b809200640c38081009501361ac8f6b0705012e20280e50afe3edc01884bd262601340258f7516b606b409e815902ae064c061404980ee0124057407780ee21840ad8019030e114c89c80a9001e41840728171080615fc6d9841d155e4d8c350903d09d614541ed40a982f2) (ReplayFast.packedGroup 6 0x35243f287850ffe488a011c2071bb1004e0128045004610ac063848b20060ffc5558013002211e406c80f5190e164401485cf260a31940348c5d047a320a07acaab200600441ff848b0856010c03b9305268d036667a8aab0b22177c86f820701b233c401c80e9a78a335206cd00300220ffc555848b085601dc67440c780462ec4604808d811a00e49e28bec811b2f747e1885f0ffe1e143f28be08047314c0118bd70bf6023407483ff018e07fc2fd865507fa00e401491ff210a44a2063c38b00523da452287810ef23d243c293610442031c7348e6b21264c7439385910e6a082c7e88ab327ba2152063c5fb0aba1f9406c8d7c811b008c5eb8029071a02340ff83fd2356045c8ff408d80864d1a011cbd7005202340638c93196232ac01140c797ae010c06340e988c2160432a8a3a818f17ec32a83fd007200a48948c2b1cfa08840e881ff04ed02365eb808d192632c4103836b266d02365eb804307fa0232060c2071bb5023601484631e3639f440087ff03d20334103877b0f0a367c6878f2b21160e5c2bf810d1ea50146245900307fe2aac2bd847900a101de09a857b0a3e3ef49c2406989de04bc943810521ee0d3c0bb80c70dca16141f2405d8dde03d2028c59b0b3a122c216912321510116022805100ba01dc046842b00d21554245900307fe2aac0088015250a3b5439080c10caa3f92060c6f1071a1d6c0b38fcf083e3b0203bcd2f026a01a42aa8a350916400c1ff8aab1f7a00449c286f680d3010c23287ff0f0a333c69a87e518ad01761058043085a17bc155805d005201dc03486f9018215542458a190a39030621692c1021a122c50c852480d3118403492c080ef10b42f782ab07e6010c03b83c50c4501de0148043258211943ff87f903da332c19e8d2d103a314a02ecc070c56122c80183ff002a11e41e990a880a3082c02e802900a201dc04684370b563a541a980c102ed02366578e6705c636ea03bcfc30416049c2488221008632bc90f8e9680a30b741058043085a18542f782ab03f600540da900702b61184960810d00a1017602e8c3b0b56004c801405d8c2a301a022c043008a01dc074805d147e188a02ec42d041e17bc02e808c81d32f6c216820f0bde301c02ec48b200604e400a805c80ef011403b80e91a22010c9a0811281d310b410785ef01d21554046848b20062aac00a859d0b363e047d9851c8227032c795408d80864d040468f2a81d300a402192c108ca1ffc3c2808d07ae00e41658221207e005480140cb822a3302046cddb022a352a03bc08d17b61554216820f0bde2f5c2458077200502360468beb178631043f287850ffe3e12046c42d041e17bc603848b200615ec03bc0151f660d3428e405da0123ecc52340458086011402e8077011a46a431140ad8262399a046c08d09de0bd404ec5b91b2215746c5408d847200d453886531ab101de0148043258246a4021802925820434216807709de122c8bc8aab0a4a16742cd86e10ce101de6ed811b1b11017602e8bfb17860b8c620405d841e17bc603900322f22aac00a81fb05ca42a2022cfc319dd00960228b47008a02bc012804519f5009602284fd00ee01741ff926726c6009400791390c6e02b2012c05d07fe09ac557936324ce03a401281550282129424a800f011a032c04e40ef830e18d4350924a813b003c89c86370c7e002c2b18349096628ea046ccf9011a2004413814d182e388c9f48029013a4872074c17500b902365198cf90ef60ce47958c1717c630642ab80e880bb023402e80a987fe019c557405da4ce023427e8317015203bc32b800b0e4616041ff9363155e39dc8168ae7251a096402e8a9881df114c05480e1806641ac10a85ef0986401c75140a9811a13f489c80b1085a02a41ff93630133084c04c40b18cae02b60058723003d02a689c808d09fa0c5c1ff9363155e04fc5388113095226a2046c025011a02a493385fb0cae114c02a84fd00161c8c2b186c9015a44e492783ff26c62abc8a681cb094a199c33580cb0df62c2c2a58ae0815b13f451986ff1616065c53b40a9811a499c2298055207617ec32b84fd00161c8c2b186c9249e02a437f845300aa40ec17c84f90df61744333914c8153114c02a8b0b0a960eca046c08d0152306471380b11ab902a6933845309fa0ffc9b18aaf2412127c8fc866f09f6453435f82f6811b340c6cb808c813318f475e839a811b114c02a903b07fe4d8c557914d1d7a044c0e584a5095a12bc0f1866715460a2c32d8f75059a36ca03bc0450152312c03b80e1013201dc2b38cf9085e00cc046810d1d7e07fc0078d0308521b4427e83170159026603b809901c3003c27e807e813301dc02c800f00721144019842f07fe041c73b902d0d263fb420786fd039a16cc26e84951b9e11042ab91e701321ffa054c04500ee05c475f842f00660234054821109fa04ea054c0a900ee159c75f80ef0cae37442278cf9085e00cc04684fd0da203845274171808a01dc05480591d7e03be0ff865701de388c71283ef001503be32b852900160ff40b88e270d9203ba0b8c1ff07de3742054d26100ef05c45e780a900ee319a054c4410f6a02a20b8cbcf02f602a463c40998f0a1fe404c853704424c2a07ac653170d026e08f80f5013503563c280d482c700145cf41018a860fc48724045808a)) (q (ReplayFast.packedGroup 6 0x1be464b40e987f238dc06f800f008600ac94e92970b2220044038a6d0ef61ff40ff915725ae36f437c80e90fe231dc634870704f503a62af832081bf003c02183f918e232dc94b880114da1dec0ff91571b7a046c37c8d0e80cb0fe401c80df278e019206fc0f51b15036e1fc8e37001e010c218802b01b629b42318f5d03fe200423d877b1b7a455c37c857b220e0f5a06dc3f91c6e003c021817b00cb21f403240c3976201a400680c300720fe40ac40c380d2004c00680c3086200e409b802b07f215ec2318f5d0ffe11ec3c29107181240dc5f040d7886204ea061c00d01ae036c00680690185035e98b8c0a80d3004c00683f900d238dc002800f01ae037c1fc843109d24a5c400856d1e45039e218800f000a13a42b88f2310024a5c06fd2a51951035e1fc8e37086213a41da8441007221f4792814101ae15b4138851b19aa101c0c08a1a81af0fe42208e37086213a42b88f23222d01a606b801301be01a414e40df802600340028c05088221f40978f2481b7302c06cc00f1819035e006933f01ae2ed2037ce69001e399a009c013219201ba063c5fb0b0501be037800f01b2031c62b40b398aa10f405940c7801a01bc06380d9001e00ac1fc83b5065a0ef476188030fe6316c328930e81b301bc0078cf301af4ebc00640c780de0034629800f275e34ba037c06f189102ce5788c56811b4f1c678406f99ea0034009808d275e00e4220807d00560fe41d2929710fa1ffc7ae804100de3c94165847d03b2074c0598221045233cc74692bf21d21d8c4d0408d99020234009800d01ae00e41fc8d89278e37e2046c00d0026035c04680c71bf632040028def086a362443e909f0bde49d46a540d7876a031c06f8dfa818f4c64046c441087e32c2009c00d0026023400790c0811b004c046831508d90236009800f001a02345ed80c3826e4c62046c013001a02340078bdb001e00ac1fc8385271e0ef476188030fe64a7c5e3408d8026003c006802b177e4a7c61d408b852e0a642bf86a10115004e0098cf480cb110402082b300dd004e21f8013001a00ac1fc83a5179a01ec94b929d0b2616644008a6d1eba1dec8ab8cef024211f427f80f10825004e006933f08da0034009933f07f230341d280ff180e2fb41d693bd17c1004e006933f0e264c62006c013001a2d1a028c44f1f2204cc031400d801a004c67d4045806606542f7821501c2107480391af069900962fd82d6801b004c0068025110602ba012c025001a004c05780c7227100360098045001a0092022c013004a011463c80af001e2ffc09f83fd005200e42208e7d08c647fc89481ff23a21ffc06d82210f0a3a5417d4045802631e40328025002600140468dcb008a374402880f51b0102360098bfe808b00e4002808d008a3862046c0d9011a305a032c013004a00149bc8dca804b004c0128cfe80c7035c032401380262d1200ad3791759004e23b8013002a33ac9dd800f085e1144031807e802b004c86484770026009400a8d19189e347c7d780390186035c66d93c51a35035e09691790866113c250856d24ea1a0c85b819a81873ebc22080650372030c79240658866113c25084e904e204c420b8f3106ae2b6c0b7829f16950056019900319dd004e009800500ca005418a8de280cb0094009814d002a093403281eb085618c40ad8cd5000a3374795877b100247941404065849a003c06b806502be34ba032c15f07fe499c1268065087a34b2032cd89155e129424f826b23be01942aa84610abe19441c08365268e081c687406587fa00a403240d7848221dc06b842b02cd035e120887707fe2abc252926702e6093c6c480d70ef620041fe849681af28b47b440659e724a3c0604015829a004c012801518fa01941fe80e680cb0c1c06b8c7d1bca0ff426880650af6110413884a10c76057465c82a107224832073c0e91b09035e0078de880cb48146f380d7251e1ffc32f8d46802b0534009802500ca039c00a8cd50252044c01c8005054637c200ac0e708560194007845107fe2aac8018ed50022005476085b31f9e168484786730d2a0414312823709124c547be84ef208204e473d913f07ae0cbc4d1899f136226cc69e82fd10f1041694884d081cf01940828c8080cb33bc23b857b001e11441ff8aab200609ac76a80111d823c4c2d98fcf094a423c182806515f6039c8bb819d084e08ec55d818504ea18d40ff81db09a2316a0a6c0250026300c0a68bd708da10ac120887702cf400c00a82410c724c547be91372081057e215815b89de18e20a6c46d180e05349bc8bb100720ff40accc09278e2fb20a6c451180e003c80183ff155615ec008826b1d823b542d98fcf211e0c1457d819d21ea45dc0c28fb10c6a09a4607413f88563e2208cc6530af2057a029c43108a613a413382710262014c20b85eb02da046438d413b8dda194c0ac41318ada3a42097c14104e1004e0098cea824f0d64905401388ee21240094117887e377a08ad01d064d031e1ff83308117194c99d4013804a004c06381eb000a11b46fa84e90ada0a9c086808a822713a42b682a7021a4ec479540c78026009406341059b1203d61fe80e983d2471a063c0c726f2314a063d379018e37f402c83fd223e07a46c440c7a6f22f5a034d2a51785004e012801303d600146288281007201160748fc3000a) (ReplayFast.packedGroup 6 0x499c01ec01f0026347200fc013001a094c00f82df00262f4c00991fd0019007e009800d04a60b7c00f402b8026003412982de803f007c0098bd2803f007c009800f1c9a00340158c7d00260034007825308a6015489c9369083a090c2778061007a0f9c031806680c34dbc9a3402b98fa3794007845300aa02840a08e4d005202d466a815503ae379c6a383fd09be066200fc00f00260034952844f003e327c72380552286036c05083fd03ae36ac6b68141023a0dca00fd2a50052003c009801f0056034c64d402b887e004c02a914301b64b1c88f880119aa1dec88881030105007e0148013001a007c1fe802a803f004c02a80db258e489c00f402b991e022464f401f82223caa009cb450056004c4da801f0056004c046825300c202ca046c08f003e004c1298061000a030c0468c5107f200ac25092690b2e075c01b9328811b007c0468012811f02dc0528253003e01840478b3081b3203490980370b523a748508248816f0294175801f011e2d4a053c1b703ca2e8a047c013003e4d7498b808d84a606c2037c36303bd019655881430295014e2d190088083370c1d08aec807b084c31581b31d7500ee016911f1412357a00fc01f168900e60168088803f11dc00f803b0026094c01583f9001e00f42c892d92559007e00f80d90072004c020803a807300e4009935d003e2ed2020c253087e067c2c8803d8bde085427b403b868e004c9ae8c49001e00e469880390076004c01e8253001e01c42c88d6f00f234da01ec03d0073004c21f819f0b2200ec1298071007100f600f80d88077019401ccbcd003f004c002802b001e007c01c803d007626d4654403d800a003c020803d18a10106002802b07f2357c7b48ca91cae1d9c0de4039803e004c002802b07f2003c01c80410402014c71a862b093a16443f492ac80a707fc129843f033e16442f784f68083007c00780410fd229b2020c49d0073007c0098005001e34a4040800500560fe488f8d5f100208043bd8f2b021a342c272915502aa110c6c3401f8026003c00f80390076010401d802b07f2003c2fd8f690ef62004740805301fa498c65b856f13ce32f2029c3f900563a0400780e7008629b201dc25300560fe488f935d1abe20040ff8dbd0df2133a01cc01f0026003c2298039007608040298e03087a02340378cd4811b080401583f9001e15ec7ae847b1c523782037c52f1e9e1644315841d09de359201dc577002500e600f801304a600ac1fc911f1abe20040ff82011b7a1be43768cd9035e4a94687401f8026003c00f80390076010662c803d87f211048e380410ffe0954564403b87f2003c0158e8118b100e601583f9223e4d746af880104021dec6268c5321fe33541fc911f10021dec795810d10061dd49ae8253076a163401c8ef9019a45b40c380b7191100e627a8c44803f0d1c01c803d0026094c01583f9087e447c6af819f100207fc2c8877b1e56043401d806f003e1bbc96582c4807700e401e8cef02f60fe4009911f10021dec79588030eea201c3b4843f033e00ac7ae86810ffe01ec00283a508fa163427f84130bc617940eb879b1df200ec04681af0f0e20ac2ec8813093603c2046cd97199900e602a800f00722a4467a806f87f2447c400877b1dce3caa01cc03d0026094c0b08575007100f6009800f007a44e44308221028201bc04681831e561dfc3bd81891002023c05382011d71023e554843d25da343c8f58dc0811b00ac1fc843f1abe080466a91011a1901be009913904420154229800f152212841f385a30c7a453433580e8807b004c007817b011a03d401e8251011d00f61fc85fb1a1e01bc914820103ae36dc3be8ec706be0d6c3ba803d00760a4c99c8ef881eb0154229802b07f2447c6af8801100e200c100877b1ec21dd46878f2b035e043468a857f01ea055481d822103ae3be4093826081eb0fe488f88010ef6331479540f1874a36742ab84df0c4e44b2046c05508a6004c007913902c2088427a84a1011a11d41f384f30b4603a680481ff1d71037e6de924081b705a443040c7888210f459e40a580262d12045c20f072e194c2bf8279046208cc87a808b02a606aa04fc6570015026603080a5000a2bc470d40919e464902046c45700aa128417f887680f308540d98457001e015425083e71d7601c2034d35f00cb114c25c88608027004c673403988ae003c89c8fbf2642106404c40138072432401c8013001a00ac1fc8065001e1274034800510921fa406b81dd155220043bd87ed07760ef423d859108da455c086811b1b5e3762034ccd5076a08d410785ef13aa07dc6ba809f003606d4051841f0af601a437c906280d310c4310851d091a1692032c00d007221240e1884907f2031a031c13508a601e201ccc4900c60194009800d07f200e4034808d21f23352034c063001a01a401c83f9278e110498c8d3480d30194106800d0026019428b844100562bc46714063802601947d7809100d2003c002806318a1030e22a844f19510246006801300ca01a40078faf09d2018c66a821b08660bd4061812d0121030e0028cc91a5615a49dc4069801a004c032806909d210cc26280051f5e018c6944069a62e18940028faf00c6349a032c013001a0fe403480c31c6e003c02180db00ca037c0748c7524c6157c4008f3b0ef607fc8ab8dbd0236))) (q (q (ReplayFast.packedGroup 6 0x2c00a801101ee36ea008c00101ee004400a800101c6002402180130016399c0568caf029211940d291648023004400ac0090002004c0058015002e007c07b8dc4803f000407180f7023a013c2008cbb1cda4b9c23d909d082a0f041f04017800203dc00b80130016338a00bc0150002038c0048017212e11ec00f811d0215007e000909708f64b9c67840178002038c00480130016321400080e30086486c3ff80d51c010056000801f17ba000400f80130016005407b8bfa802b0024000801f01c62ec49a487ff01aa2f62009d0230001002e00485fb0162002c67740118002007c603400b8016002400880131b1e000c70140138002007c02185fb0802016c5fc8c4300be2ff40a4809b184617dc23287ff0f0a031411080131ac5004600080090bf6100400b80250bee053c00881ff00260052012c00319e1007e2008e77279640b200bc0090bf6000420085f7002600540ff820d17f2004200ac04f20ce07dc11991ba802710040da9209082a4dc2008c001157e1644802800d809e10047f34007a4621dec400856508ca102c2068006801745cc0004009a1760002003c001006248c408e9196800301340158005169a000421e802b16f6002421580010872172c0034009800200ac0048015003e01640634009800210f4015800900b22d42004c3ff000210f421c8007002600340048017040a00ac12985fb0022031c5d18b6900aa4d8c89c833b0c6e002a008c00108820024015926722562cec5998011023a0004206840b002600340048017040a1412000c033000e004c0068009002e081404082530bf60ffc22880010856400c2458aab26f2004401384791e263b0451384a50b663f3c2aa908f0b42136c57d8a650d2a009403b819d043e061418893f6804b03ac09c82c301de0bcc005400180562d3c0158001003e01640b2401f8aaa001c22883ff00560104053870f22561284909852d00220d0c2d98419260d0056003845107fe004c00680170056094c2fd805524ce4d8c5d78723001618dc0514001802a009400b8013001a00ac0048a27040a1194400877b010e007c3ff87850002001c2fa8b35269e025c110814101f609b200fc013001a005c004820510021dec015801e804b00240158b4f0026003400b8205005649f45a1401f96823f6c5a740159106001e0158029000e10fc00f40078052004c0068009000a005c102802b000e058c59c85af05a208942e9934c800f004c0068009002e081400a800700b200f48018aab004e266a003c01507fe00a400380090056005c009800d004a2aac2c882d116690096009800d002e081401580a701b22ccc93e8b3a802b001c0158013001a094c00b85fb002a2db402c8024802b001c009800d002e0024102802b24fa157c00a8ba6805300dc21f8028806f00140158b4d000e155400b85fb07fe4d8c01b810d008a2aac57d8585211d0116933803d8026003400b80070056094c2fd8baf0e46027a01bc45300aa00a400490810026003400b820503f2021c1f4878126c6212c35540298056004c0068005173e001c12980170bf6499c012c0251759001e0158029000e10fc21e92eb24ce2eb2003c029002600340048017040a00ac23280071002201c2088f371ec2212c3028b55006e0884002802b1ff500a6009800d0012005c102802b005220043ff877b0f0a02140008b551d3a2cc201bc013001a005c102825d0b8e05aa003c013001a005c0048a27000e01ec0158f0516a90026004803380560d2a012c55d013d002601b802b004a2c7401990030012114421780330056005c009800d04a617ec01e8555014e2ebc1ff81071cee40b4135869305220a2c7f681e300fe16cc09281cd235a12bc2568f75034e0b3402b403d8056031c1488b79005600f45b940098056005c009800d00a60ffc73b8591008a0a440048ba701762e3a004c02b0026003400b8557175a0024687404580562cfc59e80451675014e01580c70026003412980170bf6119440387ff10961e14029829100c22e8c5d3826300d9018601580170026003401e8d0f01722e42029c02b167e2cf459d83ff008900de9bc80250056014c58d84410026003400b8b2900c6119440087ff06723cdc3c2806107fe203402c801b006e2c841658a691fa6088458f8b2505ba3df2030c05300562ca403080638056014c2b2805916410186012805300562cb458d8013001a00a43ff878501da3a72029c151085e113c2e5842f02a210a400b85fb00fd00960128b23005711dc015804d802633aa012c025002d0116816847b1cee164400b855701f100f600b8013001a119440083391e6e01aa00bc477002e2d12014c46523ba007e2208b3e802f33cc00b801f042a3afc009800d001e0ff463e8fdd1bd5007e00b801308a6007c0228cea803f005c0348453003e0384054401f80260034129801f007a0ff4014403d88a6130c049833700e100a6009800f1c9a00340eb80692272088423188071ec209846c283631a11007e2298435042a17bc0078013001a094c990804d24ea01e40294017803e2f6c00f8013001a005c8fe8c56802f220c229803d003e004c00682530cae00a42158061002e1c8c0be80628053004c006801f04a6195c0148061022e005c391814508ca4b04400810d0ef63da40ff91cf24ae018e12981d703c6380451e8e0680c3) (ReplayFast.packedGroup 6 0x42ec3ff80d51b9d002e005800f0012004400280070002339c112806504ca01bc00a90bb1a9a1854687400f8012004400280030002378c6e490bb003d002e0078009002e002c00380010012003c00b8023000a42ec01281f51a9100960088441028619e485f4017800211b485d80168047003c004800500022ffc6e590bb0015003e0048011000a0254003800f0006300c6f18dc900a2007e1328de6803700b400383f7252e4a7473e88010b2207fc3bd8dbd09ee455c37686f90c1a046c01f401780222ffc1328c0880170fdc0048011000e17bc10a84f70b2209146784009803a002c0048011000a11040008017005a02d46f790bb1bf2157c22192c0802f002c000800722f600442208c0708da486c3ff80d521763022005c0090016005c00090bb005a001c2188253002205ec22085fb041e04ec04e8465148a4b043ff811b0ff208243d687df005a13f4220800707ee4a742cc8f5d01be120c58a86f908d60fb46874017802200140038431027637dc0d481e7021e00566ec86151a91002e0038431027600048bd8011088211b4607804f254a100c2b48109181205240054009800e003c00180091bd5002e383800a8013002400880050882001c00180011bc6013c85d84031bce157c0a491e522ca002c08e811b0e0e37946eb81191bd900260088001000e45ec0018015185a15a4004804f088242ec2018c2902921c1c084800b900e1ffc42587f92396002a00ac0030002001c8bd80090882005c613921b0ffe03540c5401199aa004400d800d005a005400080e5000601240028007001e0fdc8e388010ef6020c00f8cf5005a471c400877b010604343ff8785100e1ff474083a500060004024807d19e2008c1c581a30282031467786291b39008e04082f10aba1c1c13d8ce8803f043407290bb0aea37bc0d68121071633a200ac0030002012422080070ca63f640688141021a45948e383e90946005200dc01b003b0d1c003401b801a000c00080490af63db4003843107ee05fc04884ef019633a200bc0d7000d00560008003009215fc1cb801501a2001c8bd800f041e022c13c8233203e032409e805d0dde045200ac00300020124003800f0ca64b941cb8fd914ea20da008ccd5000e0004001804922f62f32003ccf30022001c3fd800c8023001c006802d00024d640088015217602ca00ac007001a00b485880988027000c10b80008023001c7b7800d800633aa005c62d015614f2003c015000e2f34678800b00024d64008800d0001002e005800126b233c466a8011855e3122005ccf1000200bc8f98ce900023e941fb800124e6043400d8cee800f00540038023000200bc001800b2606009400b80110026007463e80030126351c5348de4802f00040059303004a00bc008801f0027479440485f1100e3d842af80010806013c001836323ae074403a80cd031e052462740118002000c12980191b09001e00a80230006005c6e48001000a001c00183a30052004c20180e30022155c8f387ff004e4c8c196925d01aa11446f54027805e009a009c00101c6000c66a8c991c76004c04d812b1c5500a60008005005e000c6d48e3d045a390c2b28027809e100c5218a3900e609bc8fd9130800f00040018049276e0094000887f004e00040018049005e47cc0038001000608ac02440078002038c1fd9099041a49cc20a841b021a00a47c78237000d00a600180291bc60fc408080470da2344a014c0031c76040472340278aae0042012c0031a35005e00180171b91008e0018bd2803f48b400ec0031bad006e3688046802f4d0c0004015819e0002009c00314d200146b3401180063462005c003060d00260018288800f02f49f04003801600040048f63000a3144005801b0016005c00980050882005400180071bdd000e00280030012003c0088e16802f002c00b846d003a004c53480050126352200ec001000a00c49168dee802f004c0028441003e0b9c00280031b95004e0008003001b006466a400b80120004234800380020024007800b01c6000c642400b80160004009804f080200247898031002e0072005c001002610040048451001e013c7898495001a055c00584fd000636840a3878d2176380200dc009001e070a006c157001613f400180810002002400780310026100402784511f96401406e88ff06fe005c14190751a22003414782e106a204f4184826f0601004e004800f0006070a005c0030012003c0008fb71bf5000e0048003262a006c00b8001006211dc200801d1e25000e012801302ae008c00580011b06000c85d8cf0804b004c0ab80230016005400082070096158c01290bb0069004e009800a8047008c00080e301e5008e0008fb71bb600040058009001e3edc0ab80c10882008c6c480bf0ef6200492191e5004a42ec73540258002002411b85f50802013c7898451006219443238711003b129400e40239f6e100401880dd200a3f2c1bf83b7001a14e413783108017001400080e318fe055c00280090046007c000800f088249f466a800b0aaa048c6ec401f800a49c4000401d90ce0f8a00bc20b05b64f82006ced7001900567db8000801300047db8008800f081400340118002006466a927d1be602ba005c03101ca101425e93130bee03747b28233003a318a004c477001203dc00040098012004c05880010026)) (q (ReplayFast.packedGroup 3 0x3d7423d929d0b2214440ff8039000200140718007007613dc6d8844706ea183401f40038002000c1fb8009000a038c00c800b1b9a3d2c6c0400b8002002c85d8003000a038c00c8009087e006c6c0400b8002001407180ae8007000c0094009979a00048198006800b3124001c01d0012004422080030002002c007800521764efc05a801504ca37e200ac0b519fd0016007800b0022001422080031bc64ac46f7400f801600240088441000e000400b802f001e08941328477009e42ec2018df90aca29a490d8d4d100e20240108f610be2343c1b1811f04c2420c0c8400f801600240088005088200046e68dcb2436) (ReplayFast.packedGroup 1 0x1d0012000400280e3003200341fb8cd51e9633bc0048003001a4a5c400877b22ae043421f802d07ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28608 : (runProg 6 (evenMask 217) (s28608,get4 s28608 0) p28608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h72 h74 h82 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u25 := (R (R (R (R Z6177 u10 10) u18 18) u74 74) u82 82)
  have u89 := (R (R (R (R Z6178 u10 10) u18 18) u74 74) u82 82)
  have u59 := (R (R (R (R Z6179 u10 10) u18 18) u74 74) u82 82)
  have u123 := (R (R (R (R Z6180 u10 10) u18 18) u74 74) u82 82)
  have u40 := (R (R (R (R (R Z7207 u10 10) u18 18) u74 74) u82 82) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1109,(R (R Z4840 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1848,(R (R Z6948 u18 18) u82 82),Z1848,Z1848⟩,⟨Z2771,(R (R Z7558 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨Z247,Z3888,Z247,Z247⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R Z5264 u56 56),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨(R Z2138 u44 44),(R (R Z7089 u18 18) u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z660,Z4428,Z660,Z660⟩,⟨Z1515,(R Z5819 u56 56),Z1515,Z1515⟩,⟨Z2341,(R (R Z7233 u10 10) u74 74),Z2341,Z2341⟩,Z3209⟩,⟨⟨Z784,Z4692,Z784,Z784⟩,⟨Z1641,Z6820,Z1641,Z1641⟩,⟨(R Z2485 u104 104),(R (R Z7399 u18 18) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z4865 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z6986,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z7676,Z2804,Z2804⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z4033 u8 8) u56 56) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5409,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2201 108),Z7136,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z691,Z4512,Z691,Z691⟩,⟨Z1545,Z6716,Z1545,Z1545⟩,⟨Z2378,(R (R Z7256 u10 10) u74 74),Z2378,Z2378⟩,(R Z3263 u123 123)⟩,⟨⟨Z822,(R (R Z4756 u8 8) u72 72),Z822,Z822⟩,⟨Z1657,Z6855,Z1657,Z1657⟩,⟨(R (R Z2589 u82 82) u116 116),Z7441,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3814,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,(R (R Z4888 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u40 (R u37 Z1962 37) 40),Z7028,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2853,Z7740,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z550 91),Z4124,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R Z5594 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),(R (R (R (R Z7174 u10 10) u18 18) u74 74) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3155⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z6748 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,Z7304,Z2418,Z2418⟩,Z3295⟩,⟨⟨(R u91 Z967 91),(R (R Z4782 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z6896,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2646 u123 123),Z7481,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3563⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3861,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5083,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),Z7058,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,⟨(R u57 Z2924 57),Z7794,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4280,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1487 85),(R Z5747 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2285 37),(R (R Z7197 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨Z759,Z4624,Z759,Z759⟩,⟨Z1618,(R (R Z6779 u18 18) u82 82),Z1618,Z1618⟩,⟨Z2445,Z7343,Z2445,Z2445⟩,Z3316⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z4805 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1813,(R (R Z6918 u18 18) u82 82),Z1813,Z1813⟩,⟨(R u37 Z2708 37),(R (R Z7520 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z4846 u8 8) u72 72),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u37 Z1878 37),(R (R Z6954 u18 18) u82 82),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7565 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3984 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5320,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2148,(R (R Z7094 u18 18) u82 82),Z2148,Z2148⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z669 u69 69),Z4444,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1524,(R Z5847 u56 56),Z1524,Z1524⟩,⟨(R Z2350 u38 38),(R (R Z7238 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z798 u8 8),Z4708,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1645,Z6827,Z1645,Z1645⟩,⟨(R u121 Z2523 121),(R (R Z7405 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R (R Z4870 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6996,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2821,Z7687,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4044 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1397 27),Z5432,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),Z7143,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z701,Z4524,Z701,Z701⟩,⟨Z1549,Z6725,Z1549,Z1549⟩,⟨Z2382,(R (R Z7263 u10 10) u74 74),Z2382,Z2382⟩,Z3268⟩,⟨⟨(R Z827 u72 72),(R (R Z4761 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6873,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,Z7448,Z2594,Z2594⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1189 85),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7039 u10 10) u18 18) u74 74) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,Z7758,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z558 91),(R Z4176 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z5611,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),(R (R Z7179 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3172⟩,⟨⟨Z733,(R Z4576 u56 56),Z733,Z733⟩,⟨(R u91 Z1585 91),(R (R Z6753 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,(R (R Z7311 u18 18) u82 82),Z2429,Z2429⟩,Z3301⟩,⟨⟨(R u91 Z977 91),(R (R Z4787 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,(R (R Z6901 u10 10) u74 74),Z1760,Z1760⟩,⟨(R u52 Z2655 52),(R (R Z7502 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3572⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨Z1234,Z5159,Z1234,Z1234⟩,⟨(R u57 Z2067 57),Z7071,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7835,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4300 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z5774,Z1500,Z1500⟩,⟨(R u101 Z2304 101),(R (R (R (R Z7204 u10 10) u18 18) u74 74) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3196⟩,⟨⟨Z765,Z4644,Z765,Z765⟩,⟨Z1624,Z6788,Z1624,Z1624⟩,⟨(R u40 Z2455 40),Z7356,(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3326⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1818,Z6927,Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R (R Z7528 u18 18) u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1129 85),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),Z6972,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z7646,Z2790,Z2790⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4004 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u27 Z1372 27),Z5376,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2160,Z7119,Z2160,Z2160⟩,(R u121 Z2979 121)⟩,⟨⟨Z674,Z4464,Z674,Z674⟩,⟨Z1529,Z5854,Z1529,Z1529⟩,⟨(R Z2355 u38 38),(R (R Z7245 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3246⟩,⟨⟨(R Z803 u8 8),Z4724,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1649,Z6837,Z1649,Z1649⟩,⟨Z2541,(R (R Z7410 u18 18) u82 82),Z2541,Z2541⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1175 85),(R (R Z4875 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1939 101),Z7004,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2830 u56 56),Z7699,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4080,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1401 27),Z5462,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),Z7161,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z711,(R Z4540 u56 56),Z711,Z711⟩,⟨(R u27 Z1554 27),(R (R Z6731 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2392,(R (R Z7281 u10 10) u74 74),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R (R Z4766 u8 8) u72 72),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6884 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2604 52),Z7456,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1996 101),(R (R Z7044 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2894,Z7768,Z2894,Z2894⟩⟩,⟨⟨Z582,Z4216,Z582,Z582⟩,⟨Z1450,Z5661,Z1450,Z1450⟩,⟨(R u108 Z2270 108),(R (R Z7186 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3178⟩,⟨⟨Z747,Z4588,Z747,Z747⟩,⟨(R u91 Z1592 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,(R (R Z7318 u18 18) u82 82),Z2433,Z2433⟩,Z3307⟩,⟨⟨Z989,(R (R Z4796 u8 8) u72 72),Z989,Z989⟩,⟨Z1765,(R (R Z6906 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u52 Z2662 52),(R (R Z7509 u18 18) u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3579⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3876,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1242,Z5180,Z1242,Z1242⟩,⟨(R u121 Z2096 121),Z7077,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z621,(R Z4356 u56 56),Z621,Z621⟩,⟨Z1505,(R Z5783 u56 56),Z1505,Z1505⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7210 u10 10) u18 18) u74 74) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3200⟩,⟨⟨Z772,(R Z4659 u56 56),Z772,Z772⟩,⟨Z1629,(R (R Z6794 u18 18) u82 82),Z1629,Z1629⟩,⟨Z2465,Z7364,Z2465,Z2465⟩,Z3341⟩,⟨⟨(R u85 Z1073 85),(R (R Z4816 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u52 (R u40 Z1824 40) 52),Z6935,(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,⟨(R u101 Z2738 101),(R (R Z7534 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R (R Z4860 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1891 101),Z6979,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2800,Z7655,Z2800,Z2800⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4020 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5399 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7128,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z2998⟩,⟨⟨Z681,Z4484,Z681,Z681⟩,⟨Z1538,(R Z5871 u56 56),Z1538,Z1538⟩,⟨Z2367,(R (R Z7251 u10 10) u74 74),Z2367,Z2367⟩,(R Z3258 u123 123)⟩,⟨⟨Z809,(R (R (R Z4747 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨Z1653,Z6850,Z1653,Z1653⟩,⟨(R u52 Z2555 52),Z7432,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3809,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z4883 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1958,Z7022,Z1958,Z1958⟩,⟨Z2841,Z7721,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5507,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z7166,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z718 u74 74),Z4556,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1564 27),Z6739,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R (R Z7290 u10 10) u74 74),Z2404,Z2404⟩,(R Z3288 u56 56)⟩,⟨⟨(R u27 Z941 27),(R (R Z4776 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1733 u38 38),Z6890,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7474,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R Z5038 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2000 101),(R (R Z7051 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2909 u104 104),Z7786,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4240 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1472 u21 21) u25 25),Z5711,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u108 Z2274 108),(R (R Z7191 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3184⟩,⟨⟨Z754,Z4604,Z754,Z754⟩,⟨Z1606,(R (R Z6765 u18 18) u82 82),Z1606,Z1606⟩,⟨Z2438,Z7337,Z2438,Z2438⟩,Z3312⟩,⟨⟨(R u52 Z1009 52),(R (R Z4801 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1788,(R (R Z6912 u10 10) u74 74),Z1788,Z1788⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7513 u18 18) u82 82),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3595⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5189 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2112,(R (R Z7083 u18 18) u82 82),Z2112,Z2112⟩,(R u57 Z2950 57)⟩,⟨⟨Z645,Z4396,Z645,Z645⟩,⟨Z1511,(R Z5798 u56 56),Z1511,Z1511⟩,⟨(R u101 Z2322 101),(R (R Z7227 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3204⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨Z1634,(R (R Z6800 u18 18) u82 82),Z1634,Z1634⟩,⟨(R u108 Z2473 108),Z7383,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3372⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4827 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u40 Z1831 40),Z6941,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7552 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1110,(R (R Z4842 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u108 Z1853 108),(R (R Z6949 u18 18) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7559 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3891,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z5273 u56 56),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7090 u18 18) u82 82),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z665 u69 69),Z4432,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1518,(R Z5834 u56 56),Z1518,Z1518⟩,⟨Z2342,(R (R Z7235 u10 10) u74 74),Z2342,Z2342⟩,Z3210⟩,⟨⟨Z790,(R Z4696 u56 56),Z790,Z790⟩,⟨Z1642,Z6823,Z1642,Z1642⟩,⟨(R u57 Z2490 57),(R (R Z7400 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1155,(R (R Z4866 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u101 Z1898 101),Z6990,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2805,Z7679,Z2805,Z2805⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1394,(R Z5412 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2203 108),Z7139,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z694 u10 10),Z4515,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1546,(R (R Z6717 u18 18) u82 82),Z1546,Z1546⟩,⟨Z2379,(R (R Z7259 u10 10) u74 74),Z2379,Z2379⟩,Z3264⟩,⟨⟨(R Z824 u72 72),(R (R Z4757 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1658,Z6869,Z1658,Z1658⟩,⟨(R (R Z2590 u82 82) u116 116),Z7442,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1186 85),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,Z7754,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),Z4140,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z5596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R (R Z7176 u10 10) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3158⟩,⟨⟨Z726,Z4568,Z726,Z726⟩,⟨(R u27 Z1572 27),(R (R Z6749 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2420,(R (R Z7308 u18 18) u82 82),Z2420,Z2420⟩,Z3297⟩,⟨⟨(R u91 Z970 91),(R (R Z4783 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,Z6898,Z1752,Z1752⟩,⟨(R u52 Z2649 52),Z7482,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3564⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3863,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5085,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z7059,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7795,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z608,Z4288,Z608,Z608⟩,⟨(R u85 Z1488 85),(R Z5748 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2287 37),(R (R Z7199 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3193⟩,⟨⟨Z760,Z4628,Z760,Z760⟩,⟨Z1620,Z6781,Z1620,Z1620⟩,⟨(R u40 Z2449 40),Z7350,(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3317⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z4806 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1814,Z6920,Z1814,Z1814⟩,⟨(R u37 Z2712 37),(R (R Z7522 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1123 85),(R (R Z4847 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1879 37),(R (R Z6956 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2780,(R (R Z7566 u18 18) u82 82),Z2780,Z2780⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z3988 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z5323 u56 56),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u108 Z2154 108),Z7109,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z670 u69 69),Z4448,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1526,(R Z5848 u56 56),Z1526,Z1526⟩,⟨(R Z2351 u38 38),(R (R Z7239 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z799 u8 8),(R Z4712 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1646,Z6829,Z1646,Z1646⟩,⟨(R u121 Z2525 121),(R (R Z7406 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u21 21),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1936 101),Z6999,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2824,Z7688,Z2824,Z2824⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4048 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z7144,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨Z1550,Z6726,Z1550,Z1550⟩,⟨Z2386,(R (R Z7264 u10 10) u74 74),Z2386,Z2386⟩,Z3270⟩,⟨⟨(R Z828 u72 72),(R (R Z4762 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6875,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2595 52),Z7451,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1190 85),(R (R Z4896 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1973 37),(R (R Z7041 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,Z7760,Z2858,Z2858⟩⟩,⟨⟨Z560,Z4188,Z560,Z560⟩,⟨(R u91 Z1430 91),(R Z5648 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),(R (R Z7182 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3173⟩,⟨⟨Z735,Z4580,Z735,Z735⟩,⟨(R u91 Z1586 91),(R (R Z6754 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R (R Z7314 u18 18) u82 82),Z2430,Z2430⟩,Z3303⟩,⟨⟨(R u91 Z980 91),(R (R Z4789 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R (R Z6902 u10 10) u74 74),Z1761,Z1761⟩,⟨(R u52 Z2656 52),(R (R Z7503 u18 18) u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3574⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨Z1236,Z5172,Z1236,Z1236⟩,⟨(R u57 Z2070 57),Z7072,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2939 121),Z7836,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4304,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1501,(R Z5775 u56 56),Z1501,Z1501⟩,⟨(R u101 Z2307 101),(R (R (R (R Z7205 u10 10) u18 18) u74 74) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3197⟩,⟨⟨Z768,Z4648,Z768,Z768⟩,⟨Z1625,Z6790,Z1625,Z1625⟩,⟨(R Z2458 u44 44),Z7357,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3331⟩,⟨⟨(R u85 Z1069 85),(R (R Z4810 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u40 Z1819 40),Z6929,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u101 Z2732 101),(R (R Z7529 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1130 85),(R (R Z4856 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6973,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2792,Z7647,Z2792,Z2792⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4008 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5377,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2168 u74 74),Z7122,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2980 121)⟩,⟨⟨Z675,Z4468,Z675,Z675⟩,⟨Z1530,(R Z5857 u56 56),Z1530,Z1530⟩,⟨Z2361,(R (R Z7246 u10 10) u74 74),Z2361,Z2361⟩,Z3247⟩,⟨⟨Z804,Z4728,Z804,Z804⟩,⟨Z1650,Z6839,Z1650,Z1650⟩,⟨(R u52 Z2544 52),Z7424,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1176 85),(R (R Z4876 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1940 101),Z7006,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2831 u56 56),Z7700,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4084,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5463,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z7162,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z712,Z4544,Z712,Z712⟩,⟨(R u27 Z1558 27),Z6733,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2398,(R (R Z7282 u10 10) u74 74),Z2398,Z2398⟩,Z3277⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4767 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6885,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,Z7458,Z2632,Z2632⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3839,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R Z4901 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1997 101),(R (R Z7047 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2900,Z7782,Z2900,Z2900⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4220,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1468 u21 21) u25 25),(R Z5668 u56 56),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u108 Z2271 108),(R (R Z7187 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3180⟩,⟨⟨Z751,Z4592,Z751,Z751⟩,⟨(R u91 Z1596 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,(R (R Z7319 u18 18) u82 82),Z2434,Z2434⟩,Z3308⟩,⟨⟨(R u52 Z999 52),(R (R Z4797 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1773,(R (R Z6907 u10 10) u74 74),Z1773,Z1773⟩,⟨(R u52 Z2663 52),(R (R Z7510 u18 18) u82 82),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3589⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1245,Z5181,Z1245,Z1245⟩,⟨(R u121 Z2100 121),Z7079,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2946⟩,⟨⟨Z640,Z4368,Z640,Z640⟩,⟨Z1507,(R Z5784 u56 56),Z1507,Z1507⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7212 u10 10) u18 18) u74 74) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨Z773,(R Z4660 u56 56),Z773,Z773⟩,⟨Z1630,(R (R Z6795 u18 18) u82 82),Z1630,Z1630⟩,⟨(R u108 Z2467 108),Z7365,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩,⟨⟨(R u85 Z1077 85),(R (R Z4820 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u40 Z1825 40),Z6936,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u101 Z2740 101),(R (R Z7536 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R (R Z4861 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1892 101),Z6980,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2801,Z7657,Z2801,Z2801⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4024 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7131,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3052⟩,⟨⟨Z685,Z4488,Z685,Z685⟩,⟨Z1539,Z6713,Z1539,Z1539⟩,⟨Z2374,(R (R Z7252 u10 10) u74 74),Z2374,Z2374⟩,(R Z3259 u123 123)⟩,⟨⟨Z813,(R (R Z4752 u8 8) u72 72),Z813,Z813⟩,⟨Z1654,Z6851,Z1654,Z1654⟩,⟨Z2573,Z7434,Z2573,Z2573⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1181,Z1181⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7024,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2843,Z7735,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),(R Z4108 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z5545,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z7170,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z720 u74 74),Z4560,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1565 27),Z6742,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R (R Z7292 u10 10) u74 74),Z2406,Z2406⟩,(R Z3290 u56 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z4777 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u38 38),Z6891,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7476,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1212,(R Z5053 u56 56),Z1212,Z1212⟩,⟨(R Z2009 u104 104),(R (R Z7052 u10 10) u74 74),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7788,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4252,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u85 Z1475 85),(R Z5713 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2275 108),(R (R Z7192 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3186⟩,⟨⟨Z755,(R Z4608 u56 56),Z755,Z755⟩,⟨Z1608,Z6770,Z1608,Z1608⟩,⟨Z2439,Z7338,Z2439,Z2439⟩,Z3313⟩,⟨⟨Z1021,(R (R Z4802 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1799,(R (R Z6914 u10 10) u74 74),Z1799,Z1799⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7516 u18 18) u82 82),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1252 u72 72),Z5258,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2117,(R (R Z7084 u18 18) u82 82),Z2117,Z2117⟩,(R u57 Z2951 57)⟩,⟨⟨Z647,(R Z4408 u56 56),Z647,Z647⟩,⟨Z1512,(R Z5803 u56 56),Z1512,Z1512⟩,⟨Z2325,(R (R Z7228 u10 10) u74 74),Z2325,Z2325⟩,Z3205⟩,⟨⟨Z777,(R Z4680 u56 56),Z777,Z777⟩,⟨Z1635,(R (R Z6801 u18 18) u82 82),Z1635,Z1635⟩,⟨(R u108 Z2474 108),Z7386,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3373⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u52 Z1834 52),Z6943,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,(R (R Z7554 u18 18) u82 82),Z2753,Z2753⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R (R Z4843 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u108 Z1859 108),(R (R Z6950 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7560 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z3976 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5294 u56 56),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2144 108),(R (R Z7092 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z666 u69 69),Z4436,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1519,Z5841,Z1519,Z1519⟩,⟨Z2345,(R (R Z7236 u10 10) u74 74),Z2345,Z2345⟩,Z3211⟩,⟨⟨Z793,Z4700,Z793,Z793⟩,⟨Z1643,Z6824,Z1643,Z1643⟩,⟨(R u121 Z2516 121),(R (R Z7401 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1158,(R (R Z4867 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z6992,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z7680,Z2806,Z2806⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1395 27),(R Z5414 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2205 108),Z7140,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3105⟩,⟨⟨Z699,Z4516,Z699,Z699⟩,⟨Z1547,Z6720,Z1547,Z1547⟩,⟨Z2380,(R (R Z7260 u10 10) u74 74),Z2380,Z2380⟩,Z3265⟩,⟨⟨(R Z825 u72 72),(R (R Z4758 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6871,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2591 u82 82) u116 116),Z7444,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1187 85),(R (R Z4891 u8 8) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1970 37),(R (R Z7037 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,Z7756,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z555 91),Z4160,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),(R Z5604 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),(R (R Z7177 u10 10) u74 74),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3161⟩,⟨⟨Z728,Z4572,Z728,Z728⟩,⟨(R u91 Z1580 91),(R (R (R (R Z6750 u10 10) u18 18) u74 74) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2424,(R (R Z7309 u18 18) u82 82),Z2424,Z2424⟩,Z3298⟩,⟨⟨(R u91 Z971 91),(R (R Z4784 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1758,Z6899,Z1758,Z1758⟩,⟨(R u52 Z2650 52),Z7486,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3569⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3864,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1229,Z5151,Z1229,Z1229⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z7068 u18 18) u82 82),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2931 121),Z7796,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4292,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u85 Z1493 85),(R Z5749 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2290 37),(R (R Z7200 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3194⟩,⟨⟨Z761,(R Z4636 u56 56),Z761,Z761⟩,⟨Z1621,Z6784,Z1621,Z1621⟩,⟨(R u40 Z2450 40),Z7351,(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3319⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z4807 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1815,Z6923,Z1815,Z1815⟩,⟨(R u37 Z2714 37),(R (R Z7525 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1124 85),(R (R Z4849 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1880 37),(R (R Z6957 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2781,Z7641,Z2781,Z2781⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z3996 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u27 Z1363 27),Z5333,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2155 108),Z7113,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z671,(R Z4456 u56 56),Z671,Z671⟩,⟨Z1527,(R Z5849 u56 56),Z1527,Z1527⟩,⟨(R Z2353 u38 38),(R (R Z7242 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3239⟩,⟨⟨(R Z801 u8 8),(R Z4716 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1647,Z6830,Z1647,Z1647⟩,⟨(R u121 Z2529 121),(R (R Z7408 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,(R (R Z4873 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u101 Z1937 101),Z7000,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2827 u56 56),Z7691,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),Z7158,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z706,Z4532,Z706,Z706⟩,⟨Z1552,Z6729,Z1552,Z1552⟩,⟨Z2388,(R (R Z7278 u10 10) u74 74),Z2388,Z2388⟩,Z3271⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6876,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),Z7452,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1974 37),(R (R Z7042 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2887,Z7761,Z2887,Z2887⟩⟩,⟨⟨Z565,Z4204,Z565,Z565⟩,⟨Z1446,(R Z5649 u56 56),Z1446,Z1446⟩,⟨(R u108 Z2268 108),(R (R Z7183 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3174⟩,⟨⟨Z739,Z4583,Z739,Z739⟩,⟨(R u91 Z1590 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R (R Z7315 u18 18) u82 82),Z2431,Z2431⟩,Z3304⟩,⟨⟨(R u91 Z982 91),(R (R Z4792 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,(R (R (R (R Z6903 u10 10) u18 18) u74 74) u82 82),Z1762,Z1762⟩,⟨(R u52 Z2657 52),(R (R Z7506 u18 18) u82 82),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1238,Z5178,Z1238,Z1238⟩,⟨(R u57 Z2080 57),Z7073,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2940 121),Z7846,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨Z1502,Z5776,Z1502,Z1502⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7206 u10 10) u18 18) u74 74) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3198⟩,⟨⟨Z770,Z4652,Z770,Z770⟩,⟨Z1626,Z6791,Z1626,Z1626⟩,⟨(R u108 Z2462 108),Z7360,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3337⟩,⟨⟨(R u85 Z1070 85),(R (R Z4811 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1821 52),(R (R Z6932 u18 18) u82 82),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2734 101),(R (R Z7530 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1131 85),(R (R Z4857 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1889 101),Z6976,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2794,Z7650,Z2794,Z2794⟩⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1379 91),(R Z5378 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z7123,Z2170,Z2170⟩,(R u121 Z2981 121)⟩,⟨⟨Z679,Z4472,Z679,Z679⟩,⟨Z1536,(R Z5869 u56 56),Z1536,Z1536⟩,⟨Z2362,(R (R Z7247 u10 10) u74 74),Z2362,Z2362⟩,Z3251⟩,⟨⟨Z806,Z4732,Z806,Z806⟩,⟨Z1651,Z6843,Z1651,Z1651⟩,⟨(R u52 Z2552 52),Z7428,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3794,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u85 Z1177 85),(R (R Z4877 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1941 101),Z7007,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,Z7703,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z522 27),Z4088,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z5467,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z7164,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z713,Z4548,Z713,Z713⟩,⟨(R u27 Z1559 27),(R (R Z6734 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,(R (R Z7284 u10 10) u74 74),Z2401,Z2401⟩,Z3280⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4769 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1712,(R (R Z6887 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2636,Z7459,Z2636,Z2636⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,(R (R Z4902 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1998 101),(R (R Z7048 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7784,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4228,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5689 u56 56),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2272 108),(R (R (R (R Z7188 u10 10) u18 18) u74 74) u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3181⟩,⟨⟨Z752,Z4596,Z752,Z752⟩,⟨(R u91 Z1597 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,Z7333,Z2435,Z2435⟩,Z3310⟩,⟨⟨Z1006,(R (R Z4798 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1786,(R (R Z6908 u10 10) u74 74),Z1786,Z1786⟩,⟨(R u52 Z2667 52),(R (R Z7511 u18 18) u82 82),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3591⟩⟩,⟨⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R Z1248 u72 72),Z5184,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2102 121),Z7080,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z642,Z4380,Z642,Z642⟩,⟨Z1509,(R Z5785 u56 56),Z1509,Z1509⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7213 u10 10) u18 18) u74 74) u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3202⟩,⟨⟨Z774,Z4668,Z774,Z774⟩,⟨Z1631,(R (R Z6796 u18 18) u82 82),Z1631,Z1631⟩,⟨(R u108 Z2468 108),Z7367,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3353⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u52 Z1828 52),Z6937,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7537 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z4862 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1894 101),Z6982,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2802,Z7658,Z2802,Z2802⟩⟩,⟨⟨Z326,(R (R Z4028 u8 8) u72 72),Z326,Z326⟩,⟨(R u91 Z1388 91),(R Z5404 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7132,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z686,(R Z4500 u56 56),Z686,Z686⟩,⟨Z1540,(R (R Z6714 u10 10) u74 74),Z1540,Z1540⟩,⟨Z2376,(R (R Z7254 u10 10) u74 74),Z2376,Z2376⟩,(R Z3260 u123 123)⟩,⟨⟨Z815,(R (R Z4753 u8 8) u72 72),Z815,Z815⟩,⟨Z1655,Z6853,Z1655,Z1655⟩,⟨Z2584,Z7435,Z2584,Z2584⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,(R (R Z4886 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u40 (R u37 Z1960 37) 40),Z7025,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2845,Z7736,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),Z4112,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R Z5568 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z7172,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z722 u74 74),Z4561,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1566 27),Z6743,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,Z7297,Z2407,Z2407⟩,Z3292⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),Z6892,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7477,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3550⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R (R Z1224 u8 8) u56 56),Z5078,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u40 Z2016 40),(R (R Z7054 u18 18) u82 82),(R u40 Z2016 40),(R u40 Z2016 40)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7789,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z596,Z4272,Z596,Z596⟩,⟨(R u85 Z1481 85),(R Z5728 u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2276,(R (R Z7193 u10 10) u74 74),Z2276,Z2276⟩,Z3187⟩,⟨⟨Z757,Z4616,Z757,Z757⟩,⟨Z1616,Z6773,Z1616,Z1616⟩,⟨(R u40 Z2443 40),Z7340,(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3314⟩,⟨⟨Z1032,(R (R Z4803 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1808,(R (R Z6915 u10 10) u74 74),Z1808,Z1808⟩,⟨Z2700,(R (R Z7517 u18 18) u82 82),Z2700,Z2700⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3885,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1253 u72 72),Z5259,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2122,(R (R Z7085 u18 18) u82 82),Z2122,Z2122⟩,(R u57 Z2952 57)⟩,⟨⟨Z654,Z4412,Z654,Z654⟩,⟨Z1513,Z5805,Z1513,Z1513⟩,⟨Z2329,(R (R Z7229 u10 10) u74 74),Z2329,Z2329⟩,Z3206⟩,⟨⟨Z778,Z4684,Z778,Z778⟩,⟨Z1636,(R (R Z6803 u18 18) u82 82),Z1636,Z1636⟩,⟨Z2477,Z7387,Z2477,Z2477⟩,Z3375⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4836 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u52 (R u40 Z1837 40) 52),Z6944,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,⟨Z2758,(R (R Z7555 u18 18) u82 82),Z2758,Z2758⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1115,Z1115⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6953 u18 18) u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7564 u18 18) u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3980 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5309 u56 56),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2145 108),(R (R Z7093 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z668 u69 69),Z4440,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1520,(R Z5843 u56 56),Z1520,Z1520⟩,⟨Z2348,(R (R Z7237 u10 10) u74 74),Z2348,Z2348⟩,Z3219⟩,⟨⟨Z796,Z4704,Z796,Z796⟩,⟨Z1644,Z6826,Z1644,Z1644⟩,⟨(R u121 Z2519 121),(R (R Z7402 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z1167,(R (R Z4869 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1901 101),Z6995,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2817,Z7685,Z2817,Z2817⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z4040 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1396 27),Z5431,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2222 u123 123),Z7142,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3106 57)⟩,⟨⟨Z700,Z4520,Z700,Z700⟩,⟨Z1548,Z6722,Z1548,Z1548⟩,⟨Z2381,(R (R Z7262 u10 10) u74 74),Z2381,Z2381⟩,Z3267⟩,⟨⟨Z826,(R (R Z4759 u8 8) u72 72),Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6872,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7447,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1188 85),(R (R Z4892 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),(R (R Z7038 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,Z7757,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z5606,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R (R Z7178 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3166⟩,⟨⟨Z729,(R Z4575 u56 56),Z729,Z729⟩,⟨(R u91 Z1584 91),(R (R Z6752 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,(R (R Z7310 u18 18) u82 82),Z2427,Z2427⟩,Z3299⟩,⟨⟨(R u91 Z973 91),(R (R Z4785 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,Z6900,Z1759,Z1759⟩,⟨(R u52 Z2651 52),(R (R Z7501 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3570⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨Z1232,Z5154,Z1232,Z1232⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z7070,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2932 121),Z7834,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4296,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1496 u89 89),(R Z5770 u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7203 u10 10) u18 18) u74 74) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3195⟩,⟨⟨Z764,Z4640,Z764,Z764⟩,⟨Z1622,Z6787,Z1622,Z1622⟩,⟨Z2451,Z7353,Z2451,Z2451⟩,Z3322⟩,⟨⟨(R Z1040 u116 116),(R (R Z4808 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1817,Z6926,Z1817,Z1817⟩,⟨(R Z2722 u21 21),(R (R Z7526 u18 18) u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1125 85),(R (R Z4852 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1881 37),(R (R Z6958 u18 18) u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2784,Z7643,Z2784,Z2784⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4000 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u27 Z1365 27),Z5366,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z7118,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z673,Z4460,Z673,Z673⟩,⟨Z1528,(R Z5853 u56 56),Z1528,Z1528⟩,⟨(R Z2354 u38 38),(R (R Z7243 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3245⟩,⟨⟨(R Z802 u8 8),(R Z4720 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1648,Z6833,Z1648,Z1648⟩,⟨Z2537,(R (R Z7409 u18 18) u82 82),Z2537,Z2537⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1174 u21 21),(R (R Z4874 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1938 101),Z7003,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2829 u56 56),Z7696,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z5452,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),Z7160,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z707,Z4536,Z707,Z707⟩,⟨Z1553,Z6730,Z1553,Z1553⟩,⟨Z2389,(R (R Z7280 u10 10) u74 74),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z830,(R (R Z4765 u8 8) u72 72),Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6877,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),Z7455,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R (R Z7043 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,Z7762,Z2889,Z2889⟩⟩,⟨⟨Z570,Z4212,Z570,Z570⟩,⟨Z1447,(R Z5659 u56 56),Z1447,Z1447⟩,⟨(R u108 Z2269 108),(R (R Z7185 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3175⟩,⟨⟨Z742,Z4584,Z742,Z742⟩,⟨(R u91 Z1591 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,(R (R Z7317 u18 18) u82 82),Z2432,Z2432⟩,Z3305⟩,⟨⟨Z985,(R (R (R Z4795 u8 8) u56 56) u72 72),Z985,Z985⟩,⟨Z1763,(R (R Z6905 u10 10) u74 74),Z1763,Z1763⟩,⟨(R u52 Z2661 52),(R (R Z7507 u18 18) u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3578⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1240,(R Z5179 u56 56),Z1240,Z1240⟩,⟨(R u121 Z2093 121),Z7076,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7848,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,Z4312,Z619,Z619⟩,⟨Z1504,Z5780,Z1504,Z1504⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7209 u10 10) u18 18) u74 74) u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3199⟩,⟨⟨Z771,Z4656,Z771,Z771⟩,⟨Z1627,Z6792,Z1627,Z1627⟩,⟨Z2464,Z7361,Z2464,Z2464⟩,Z3339⟩,⟨⟨(R u85 Z1072 85),(R (R Z4812 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1822,Z6934,Z1822,Z1822⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7533 u18 18) u82 82),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R (R Z4858 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z6977,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,Z7654,Z2797,Z2797⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4016 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),Z5379,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,Z7126,Z2188,Z2188⟩,(R u121 Z2982 121)⟩,⟨⟨Z680,Z4476,Z680,Z680⟩,⟨Z1537,(R Z5870 u56 56),Z1537,Z1537⟩,⟨Z2365,(R (R Z7248 u10 10) u74 74),Z2365,Z2365⟩,Z3257⟩,⟨⟨Z807,(R (R Z4744 u8 8) u72 72),Z807,Z807⟩,⟨Z1652,Z6846,Z1652,Z1652⟩,⟨(R u52 Z2553 52),Z7429,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3437⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u85 Z1178 85),(R (R Z4882 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1957 u104 104),Z7008,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2839,Z7720,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),Z4096,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R Z5490 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z7165,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z717,Z4552,Z717,Z717⟩,⟨(R u27 Z1560 27),Z6736,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R (R Z7285 u10 10) u74 74),Z2403,Z2403⟩,Z3283⟩,⟨⟨Z936,(R (R Z4774 u8 8) u72 72),Z936,Z936⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,⟨Z2639,Z7460,Z2639,Z2639⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,(R (R Z4903 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1999 101),(R (R Z7050 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7785,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4232,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1470 u25 25),(R Z5703 u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2273 108),(R (R Z7190 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3182⟩,⟨⟨Z753,Z4600,Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z6763 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u40 Z2437 40),Z7334,(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3311⟩,⟨⟨(R u52 Z1008 52),(R (R Z4800 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1787,(R (R Z6911 u10 10) u74 74),Z1787,Z1787⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7512 u18 18) u82 82),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1250 u72 72),(R Z5188 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2109 121),Z7081,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z643,Z4384,Z643,Z643⟩,⟨Z1510,Z5796,Z1510,Z1510⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7214 u10 10) u18 18) u74 74) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3203⟩,⟨⟨Z775,Z4672,Z775,Z775⟩,⟨Z1632,(R (R Z6797 u18 18) u82 82),Z1632,Z1632⟩,⟨Z2471,Z7369,Z2471,Z2471⟩,Z3359⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4826 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u52 (R u40 Z1830 40) 52),Z6940,(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7538 u18 18) u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u82 82),(R (R (R Z4864 u8 8) u56 56) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1895 101),Z6983,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2803,Z7673,Z2803,Z2803⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4032 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1390 91),Z5405,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2198 108),Z7135,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z687,Z4504,Z687,Z687⟩,⟨Z1541,Z6715,Z1541,Z1541⟩,⟨Z2377,(R (R Z7255 u10 10) u74 74),Z2377,Z2377⟩,(R Z3262 u123 123)⟩,⟨⟨Z819,(R (R Z4755 u8 8) u72 72),Z819,Z819⟩,⟨Z1656,Z6854,Z1656,Z1656⟩,⟨(R Z2588 u116 116),Z7438,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,(R (R Z4887 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7026,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2850,Z7739,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5587,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),(R (R Z7173 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z723 u74 74),Z4563,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1570 27),Z6746,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,Z7298,Z2414,Z2414⟩,Z3294⟩,⟨⟨(R u91 Z964 91),(R (R Z4781 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1736,Z6895,Z1736,Z1736⟩,⟨(R (R Z2645 u116 116) u123 123),Z7478,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3551⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3860,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5082,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z7057,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,⟨(R u57 Z2915 57),Z7790,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4276,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u85 Z1482 85),(R Z5734 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2278 37),(R (R Z7196 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3188⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨Z1617,Z6774,Z1617,Z1617⟩,⟨(R u40 Z2444 40),Z7341,(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3315⟩,⟨⟨(R Z1036 u82 82),(R (R Z4804 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1812,(R (R Z6916 u10 10) u74 74),Z1812,Z1812⟩,⟨(R u37 Z2703 37),(R (R Z7519 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5262,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2134,(R (R Z7086 u18 18) u82 82),Z2134,Z2134⟩,(R u57 Z2953 57)⟩,⟨⟨Z656,Z4416,Z656,Z656⟩,⟨Z1514,(R Z5813 u56 56),Z1514,Z1514⟩,⟨Z2336,(R (R Z7232 u10 10) u74 74),Z2336,Z2336⟩,Z3208⟩,⟨⟨Z783,Z4688,Z783,Z783⟩,⟨Z1640,(R (R Z6804 u18 18) u82 82),Z1640,Z1640⟩,⟨(R u108 Z2480 108),Z7390,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3376⟩,⟨⟨Z1095,(R (R Z4838 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z1846 108),(R (R Z6947 u18 18) u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2762,(R (R Z7556 u18 18) u82 82),Z2762,Z2762⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28608 ok28608)
