import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s40306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067553) (lf 1153006175592775706) (lf 57349)) (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1044933529370951694) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 8117261023746805940236) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 3178801) (lf 8707709976285125509168) (lf 92919001325701)) (node (lf 15637749927) (lf 15033172012) (lf 15637749927) (lf 15637749927)) (node (lf 7047012361) (lf 1062957276212330564) (lf 7047012361) (lf 7047012361)) (node (lf 8389500973) (lf 8781641047976964751372) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230220957683957892) (lf 3441009) (lf 8781541999571487998020) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 810733698323677212) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 8559919828922833928200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 1062927584633421838) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521685) (lf 17047249022) (lf 1153052355081388112) (lf 51129505521685)) (node (lf 94905178124558541550665754) (lf 1144037459110920236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8560172030501967134728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727732019293) (lf 1062930883168305172) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1138823) (lf 141303956119745) (lf 792721500716531744) (lf 1138823)) (node (lf 123705863954585) (lf 1144050657881211000) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744829) (lf 882803943590625306) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076843046387410583718) (lf 9445453618654073847820) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85771370446980) (lf 3440961) (lf 1044931877553176624) (lf 85771370446980)) (node (lf 7181033517) (lf 116560715481146) (lf 7181033517) (lf 7181033517)) (node (lf 1794243) (lf 1466448) (lf 1794243) (lf 1794243)) (node (lf 8523735119) (lf 9445399576558056931342) (lf 8523735119) (lf 8523735119))) (node (node (lf 18143619768329) (lf 3375485) (lf 8707854102468317904964) (lf 18143619768329)) (node (lf 11363716797751741530132) (lf 7084387479601361141788) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6376104027) (lf 5682263782215928414216) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 8781713106670514438158) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 864776899690758172) (lf 8707863122861712195676) (lf 121506572230797)) (node (lf 33539064504349) (lf 806225706286743560) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 1152996279988125704) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719085) (lf 8781695095570539806740) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 8117450185926272122912) (lf 4630618117)) (node (lf 15369314467) (lf 117658213859356) (lf 15369314467) (lf 15369314467)) (node (lf 9445602264933595545760) (lf 12013797408) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500738601) (lf 8781496932788888633356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570256915) (lf 3293515) (lf 8707908134668730171440) (lf 5570256915)) (node (lf 59926672416781) (lf 136354475212896) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 15839158380) (lf 5436465167) (lf 5436465167)) (node (lf 7449944113) (lf 7231916388498450808846) (lf 7449944113) (lf 7449944113))) (node (node (lf 828750302635262088) (lf 10469531676) (lf 1153030364848586822) (lf 828750302635262088)) (node (lf 2023609) (lf 9298167905236374257692) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 8191047997842755108872) (lf 68725987057749) (lf 68725987057749)) (node (lf 2040055) (lf 8117288049742616723476) (lf 2040055) (lf 2040055))) (node (node (lf 8117414155484147122316) (lf 810734803673841694) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 95509714816837451367415836) (lf 1153019920025387016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140752589668572) (lf 8781713103371979554824) (lf 140752589668572) (lf 140752589668572)) (node (lf 2089087) (lf 792718202181648410) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3162395) (lf 127554087092256) (lf 2617368583)) (node (lf 11745435815) (lf 125354929586206) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276964839618) (lf 990895284127760444) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 9395896332) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 122058407919676) (lf 83418980840616371656237060)) (node (lf 1071961176731410598) (lf 1116976278525018136) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 1153057309192093790) (lf 14698569875) (lf 14698569875)) (node (lf 13577380159482652917808) (lf 107761669537806) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 8043618172539944263818) (lf 12886040640) (lf 14898937936) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 8486529186987256873000) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 7305703361494888349704) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 882786896194338836) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 139651063988268) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913244) (lf 990890333708189708) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13134604257418583777378) (lf 6936642381429482881036) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881518900173848766) (lf 107762474844186) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 155655) (lf 8658034753) (lf 129752707727386) (lf 155655)) (node (lf 53330676293663) (lf 1135024763170685014) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 806229005626982420) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455))) (node (node (lf 756688309476966532) (lf 3522869) (lf 8191237171017337569328) (lf 756688309476966532)) (node (lf 12416589993) (lf 17046683692) (lf 12416589993) (lf 12416589993)) (node (lf 7047094281) (lf 108863664291910) (lf 7047094281) (lf 7047094281)) (node (lf 139104127590605) (lf 8781650055176219508748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3424627) (lf 999906875724660804) (lf 5838725143)) (node (lf 12886352046) (lf 1008892084880769052) (lf 12886352046) (lf 12886352046)) (node (lf 12618104422856248672278) (lf 5682236760618164142088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 864774700667502616) (lf 130856648556636) (lf 33537050976269)) (node (lf 138001528610971) (lf 8486457139288823463994) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025162911) (lf 891787498379329544) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 122055723565076) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 1157564759124213952) (lf 8560081971703559094304) (lf 1204363)) (node (lf 123708011454621) (lf 10200907800) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 98416626106394) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274597) (lf 792710505600253964) (lf 7047274597) (lf 7047274597))) (node (node (lf 1215997190170861574) (lf 3178821) (lf 122057602613296) (lf 1215997190170861574)) (node (lf 1342130966160048162) (lf 136351925076026) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925259) (lf 135804450734160) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 7305604285601620901902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 3473789) (lf 8781650085962545086532) (lf 88520954929301)) (node (lf 12685058197) (lf 9150422815860589019164) (lf 12685058197) (lf 12685058197)) (node (lf 6376087579) (lf 7305577260705321746440) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 7231817312605183361044) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682645) (lf 1008892087766876188) (lf 9445777921807710224476) (lf 121506840682645)) (node (lf 68723570860061) (lf 882803942382665736) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 129751499767816) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653501) (lf 6936696432321592819738) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122437) (lf 3162383) (lf 8781532972581023940640) (lf 1122437)) (node (lf 15369314437) (lf 136349911810076) (lf 15369314437) (lf 15369314437)) (node (lf 565315) (lf 1112496871911751728) (lf 565315) (lf 565315)) (node (lf 860201) (lf 8117450174931155845132) (lf 860201) (lf 860201))) (node (node (lf 10403111059) (lf 3359063) (lf 7305793462074738245692) (lf 10403111059)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 16577839214) (lf 7449862223) (lf 7449862223)) (node (lf 8657936489) (lf 8117360104038119899150) (lf 8657936489) (lf 8657936489))) (node (node (lf 50029859659795) (lf 13087522846) (lf 129755660517446) (lf 50029859659795)) (node (lf 1564839) (lf 9150620974244193681436) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 6936696422425988169736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710259515496) (lf 7231916391796985692180) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 52229017165851) (lf 1008893184392585246) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472891) (lf 1112473779751305228) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589652128) (lf 6936615359831718608908) (lf 140752589652128) (lf 140752589652128)) (node (lf 115457138711701987074490430) (lf 8560081968405024210970) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208302727) (lf 3293467) (lf 8191345248612301635616) (lf 11208302727)) (node (lf 15503515811) (lf 11274649640) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 1112497972765573188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1062926485121794060) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3514795) (lf 140750105870396) (lf 99516339626131)) (node (lf 1071961176664227982) (lf 8264852999531353325596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 1153057309863182440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007715) (lf 8781532962685419290638) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236565) (lf 14362894422) (lf 17180917840) (lf 18143888236565)) (node (lf 12416622761) (lf 864790088797028396) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 8560081958509419560968) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8255266875) (lf 8560172037099036901396) (lf 8255266875) (lf 8255266875))) (node (node (lf 122606218076311) (lf 1144021519816441908) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 1112516660705427468) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425541) (lf 81373255860236) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658083965) (lf 8707745992987516633114) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 548883) (lf 141304359002337) (lf 8560280126788628873242) (lf 548883)) (node (lf 10625612834976808796184) (lf 1144037463741677664) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567473) (lf 1112497969544347668) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 7231844329804901122060) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1171595) (lf 3391803) (lf 891809488611885104) (lf 1171595)) (node (lf 15637881001) (lf 123156980039726) (lf 15637881001) (lf 15637881001)) (node (lf 745539) (lf 990900781685899334) (lf 745539) (lf 745539)) (node (lf 138554371817676) (lf 5682263785514463297550) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 14429659287) (lf 3408249) (lf 1153029265336959044) (lf 14429659287)) (node (lf 483379) (lf 1144000075715149852) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 7231763262812585050120) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 140747018862606) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223397525) (lf 711654512359882780) (lf 130856782774366) (lf 88521223397525)) (node (lf 1126003273486450842) (lf 9371954901322555981888) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621479638) (lf 8707754990291166740488) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792889672658288700) (lf 140747421515796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3252619) (lf 103364830920736) (lf 1597587)) (node (lf 8265006124671624773784) (lf 86871887822876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728433) (lf 990890334647713818) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274537) (lf 8560081960708442816524) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593105864873598982) (lf 3342661) (lf 140749300564016) (lf 9961593105864873598982)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (node (lf 13758931085) (lf 129754385449040) (lf 13758931085) (lf 13758931085)) (node (lf 139654017630382) (lf 8781343811501069385742) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 101715631349909) (lf 3408255) (lf 8781713136357328388164) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 9298023790048298139676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853147) (lf 8707529810309797806088) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 8117261028144852451348) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386137229) (lf 1116978478823964700) (lf 9445777922907221852254) (lf 103914386137229)) (node (lf 35738221912093) (lf 135798813491208) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695248) (lf 8707854069482969071624) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664395965) (lf 87971265249306) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 10738073632) (lf 13221601413)) (node (lf 125355601182852) (lf 10603560990) (lf 125355601182852) (lf 125355601182852)) (node (lf 1614019) (lf 1112510066051481648) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 9445615748240659480588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3178845) (lf 8707746011679214305340) (lf 1220629)) (node (lf 97318524477583) (lf 139654620758136) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223439) (lf 1044956071842349148) (lf 6510223439) (lf 6510223439)) (node (lf 8657936433) (lf 8781442890692871716878) (lf 8657936433) (lf 8657936433))) (node (node (lf 10404369013426366930962) (lf 548908) (lf 8707854103567829532742) (lf 10404369013426366930962)) (node (lf 2023591) (lf 7822176178857304195102) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 87970057289736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259417144) (lf 8560081965106489327636) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52228882882575) (lf 1026927928699289640) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138589) (lf 1112492471449255948) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772475619) (lf 78074720927756) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887615) (lf 7305757414586021543962) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 9445723845626832846880) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 126455112319016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661100425350) (lf 16577495108) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846282987) (lf 122055186694156) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 3539301) (lf 8707908141265799938108) (lf 117108525703317)) (node (lf 3288719405) (lf 6862945485923151052828) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 5903588682303826657288) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 8191246159524894654478) (lf 2056437) (lf 2056437))) (node (node (lf 15944730714125) (lf 15301959780) (lf 1071977664975962192) (lf 15944730714125)) (node (lf 12953526425) (lf 1008911876090232876) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 103363220307976) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 891794095449096212) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 1116994971498381370) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 882803942785318926) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 9445399575458545303564) (lf 15369789637) (lf 15369789637)) (node (lf 70927023808609) (lf 108861986488346) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138821) (lf 141304358772929) (lf 8707908122574102265882) (lf 1138821)) (node (lf 88521357631641) (lf 1135033563021803622) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288176160) (lf 990890334245060628) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407143526599) (lf 8191075021639542636556) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147336437276676) (lf 3309885) (lf 8781541988576371720240) (lf 147336437276676)) (node (lf 128104984289417) (lf 105565196386356) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679555) (lf 1112518863621029958) (lf 1679555) (lf 1679555)) (node (lf 8523735147) (lf 666610815545278478) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429708439) (lf 3506553) (lf 129755526299716) (lf 14429708439)) (node (lf 1466515) (lf 9297942725255005323292) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 8190993954647226564616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 8781650056275731136526) (lf 8389566549) (lf 8389566549))) (node (node (lf 86322065875085) (lf 85771235459100) (lf 140753058660456) (lf 86322065875085)) (node (lf 35738222026797) (lf 9298276029010826690656) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088606) (lf 999873890375827464) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768189) (lf 8781641052375011262484) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 872488965) (lf 3383707) (lf 8707709967489032486944) (lf 872488965)) (node (lf 1335331) (lf 98966515908636) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 1062947928685772826) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032805) (lf 7305757406889440149516) (lf 8121032805) (lf 8121032805))) (node (node (lf 783713206178758790) (lf 3162443) (lf 9445723854422925869104) (lf 783713206178758790)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (node (lf 1062970472097415308) (lf 14898937907) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449976913) (lf 720654011073822734) (lf 7449976913) (lf 7449976913))) (node (node (lf 720660063086346376) (lf 1138755) (lf 999907975236288582) (lf 720660063086346376)) (node (lf 1515699) (lf 8265105201110486532124) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 7305604282303086018568) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 7231844334202947633172) (lf 991351) (lf 991351))) (node (node (lf 6936696433977169445004) (lf 1144000076588236828) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810925) (lf 999897532694511624) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 8781650052977196253192) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 8707583863400931000346) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1062937480238071840) (lf 1105927)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1112496872717058108) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 8191246158425383026700) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980732527781374738436) (lf 3293533) (lf 8117459208518689669180) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 8412417942723020161048) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 1044957171353976926) (lf 14698586323) (lf 14698586323)) (node (lf 7047094321) (lf 8117414147233648443406) (lf 7047094321) (lf 7047094321))) (node (node (lf 102814874558611) (lf 12080734260) (lf 9445777909713082318918) (lf 102814874558611)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928845) (lf 8707583853505326350344) (lf 123709890928845) (lf 123709890928845)) (node (lf 9445854497302812360888) (lf 8117414150532183326740) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282395) (lf 123154631229484) (lf 105014166282395) (lf 105014166282395)) (node (lf 864795044787683484) (lf 135799081926668) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 8707709964190497603610) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3195179) (lf 8781713116566119088160) (lf 1122313)) (node (lf 10920940896786378440712) (lf 12080021548) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047012421) (lf 1112511166905303108) (lf 7047012421) (lf 7047012421)) (node (lf 7315742765) (lf 140746884644876) (lf 7315742765) (lf 7315742765))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 8117459212916736180292) (lf 6641530511650192507012)) (node (lf 3288703017) (lf 8486258964412544385052) (lf 3288703017) (lf 3288703017)) (node (lf 134704470204565) (lf 630578719991365640) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056439) (lf 9445624756539425865742) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 16644595832) (lf 1062977062656868432) (lf 51129237069837)) (node (lf 16711622809) (lf 1135023662652096556) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 7305793433487435923464) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846250171) (lf 9932767252) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104918) (lf 1008911878976176192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 16577052686) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 7231817308207136849932) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023611969) (lf 999883785980477466) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 8658067521) (lf 120956614574106) (lf 155653)) (node (lf 35736342749213) (lf 1135012668542779456) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325179) (lf 1112516660839645198) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 8191048000041778364428) (lf 15906676933) (lf 15906676933))) (node (node (lf 756688309476966532) (lf 3211569) (lf 7305793455477668479024) (lf 756688309476966532)) (node (lf 97318121824393) (lf 15301640236) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047094341) (lf 1112519962998456388) (lf 7047094341) (lf 7047094341)) (node (lf 68726792429613) (lf 9445723834631716569100) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309060) (lf 3457393) (lf 9445624786226239815748) (lf 7822230220957885309060)) (node (lf 105564995961000) (lf 837755296490553372) (lf 105564995961000) (lf 105564995961000)) (node (lf 9003002017000365523092) (lf 8707493781512778776584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056371) (lf 1071934784022380558) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477261) (lf 702645114081869848) (lf 122060555403356) (lf 33537319477261)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424395685918) (lf 8707745983091911983112) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889492573) (lf 1071938082557263892) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1204359) (lf 1157564759124410592) (lf 96767761055776) (lf 1204359)) (node (lf 123708011454623) (lf 1144052853146370172) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1112496870435356698) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 6936768482219049484300) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3506497) (lf 1062946276331094064) (lf 918820095354028164)) (node (lf 7181131821) (lf 123157785346106) (lf 7181131821) (lf 7181131821)) (node (lf 1925315) (lf 974928) (lf 1925315) (lf 1925315)) (node (lf 8523735087) (lf 5903651735997144842254) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143619751945) (lf 3391869) (lf 8781641078763290329156) (lf 18143619751945)) (node (lf 12685090997) (lf 7822257242551085383708) (lf 12685090997) (lf 12685090997)) (node (lf 6241869907) (lf 5903624711100845686792) (lf 6241869907) (lf 6241869907)) (node (lf 16980582645) (lf 9445804900524521013262) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 954848892238331932) (lf 9445732885811436437596) (lf 121508719730843)) (node (lf 68723570860085) (lf 806229004821676040) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 120955406614536) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 9445777882225291624468) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 8191237162221244547104) (lf 4630683653)) (node (lf 15369412771) (lf 123155772080156) (lf 15369412771) (lf 15369412771)) (node (lf 9445602264933595480224) (lf 16577200160) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047258153) (lf 7305793435686459179020) (lf 7047258153) (lf 7047258153))) (node (node (lf 10134659219) (lf 3342667) (lf 8781695110963702595632) (lf 10134659219)) (node (lf 59927477723149) (lf 138553498501216) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 16577822828) (lf 6375989319) (lf 6375989319)) (node (lf 8657952849) (lf 7305703364793423233038) (lf 8657952849) (lf 8657952849))) (node (node (lf 1269787) (lf 13087506460) (lf 120959567364166) (lf 1269787)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 8559982879317617229832) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089207) (lf 8560009907512451268628) (lf 2089207) (lf 2089207))) (node (node (lf 8117414157133615890572) (lf 837756401438113822) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714830349899516968988) (lf 806222408020246540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709958095008) (lf 9445804897225986129928) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023726687) (lf 96767358402586) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764852231) (lf 3195163) (lf 129753110380576) (lf 4764852231)) (node (lf 11342766215) (lf 136350046027806) (lf 11342766215) (lf 11342766215)) (node (lf 954875284410613892) (lf 1112510066856788028) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8255283307) (lf 990868890010124300) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321931657363) (lf 3342687) (lf 127555966140476) (lf 86321931657363)) (node (lf 1071953480082833550) (lf 1134990677302935576) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 1112518865902731368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 8191237152325639897102) (lf 1007733) (lf 1007733))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 15570108496) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 9150611973642008690728) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 792708306576998408) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 107762072190996) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671898681500) (lf 1112510063635562508) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 13134568226422340206660) (lf 7231790286609372577804) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9408965512754617893054) (lf 8117450182627737239578) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 130852219371546) (lf 286727)) (node (lf 35736342732825) (lf 1117015862219309152) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 846775146168942612) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 9445426597056309575692) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 92369178402950) (lf 3359031) (lf 8560172052492199690288) (lf 92369178402950)) (node (lf 11879653513) (lf 102266258800686) (lf 11879653513) (lf 11879653513)) (node (lf 1477237857751449668) (lf 135802974240838) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1135037413930598604) (lf 8781695091172493295628) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 3539315) (lf 1044942872669454404) (lf 10268893331)) (node (lf 105564995961000) (lf 1026906483658686492) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 5903597689503081414664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 127552879132686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237020685) (lf 1008889888743620632) (lf 140752253354076) (lf 51129237020685)) (node (lf 855787295844221082) (lf 9150539925943575281722) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 108860778528776) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 1157564758855778496) (lf 8707655924293503942688) (lf 1335435)) (node (lf 123708011454617) (lf 116558433779736) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 135800021450778) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498665) (lf 96766418878476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1216014782356905990) (lf 3195205) (lf 127555160834096) (lf 1216014782356905990)) (node (lf 1342130966965370924) (lf 138550948364346) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1053962173263921290) (lf 122057803939920) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 139654017663206) (lf 693632413309550606) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 84122774184073) (lf 3539325) (lf 8707908145663846449220) (lf 84122774184073)) (node (lf 16443220149) (lf 9297996768450533867548) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 666607517010395144) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 7305604288900155785236) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1008892084880957468) (lf 8781713149551467921500) (lf 103914654638221)) (node (lf 35738221977645) (lf 1112496869227397128) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 130851011411976) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224522429) (lf 7231844337501482516506) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 9445615759235775758368) (lf 13221568645)) (node (lf 15369412741) (lf 138548935098396) (lf 15369412741) (lf 15369412741)) (node (lf 581699) (lf 135801497845808) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 8560172032700990390284) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161207443) (lf 3408215) (lf 107764756545596) (lf 14161207443)) (node (lf 61026184060943) (lf 138553766936676) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 17180917811) (lf 6375989263) (lf 6375989263)) (node (lf 7315726417) (lf 8191147080333092323342) (lf 7315726417) (lf 7315726417))) (node (node (lf 10404224882845128286226) (lf 11275427880) (lf 130855172161606) (lf 10404224882845128286226)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 7231844327605877866504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 792714903646765076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18144022421519) (lf 1116979578335592478) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665309) (lf 806241099718197260) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 7231763265011608305676) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985967) (lf 8707655920994969059354) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3326235) (lf 8560280130087163756576) (lf 13355786375)) (node (lf 11745419399) (lf 95668786282536) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 107764152664132) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 1071933684510752780) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525670547) (lf 3391845) (lf 8560280145480326545468) (lf 117108525670547)) (node (lf 1450033) (lf 9371657643955939688476) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1153052358504087662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007699) (lf 9445615749340171108366) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236557) (lf 15033524320) (lf 999920069864292432) (lf 18143888236557)) (node (lf 12416622745) (lf 1135006070465789996) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 8781442887394336833544) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 8707745989688981749780) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 864793392365174842) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 1112518859728715788) (lf 4362592287) (lf 4362592287)) (node (lf 15638241507) (lf 8117234002149041668108) (lf 15638241507) (lf 15638241507)) (node (lf 70927023841377) (lf 8781532969282489057306) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548899) (lf 141304359002305) (lf 8707854079378573721626) (lf 548899)) (node (lf 10625756950164884652056) (lf 1035953271707844708) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567457) (lf 98416223453204) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 720652911562194956) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3522875) (lf 108863462883376) (lf 1269899)) (node (lf 15637749897) (lf 136351119769646) (lf 15637749897) (lf 15637749897)) (node (lf 876611) (lf 999907980940656710) (lf 876611) (lf 876611)) (node (lf 1135037413930598604) (lf 6936642382528994508814) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546515) (lf 3424633) (lf 120959433146436) (lf 10671546515)) (node (lf 1482931) (lf 6862972507520915324956) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 639585919246123016) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 8560280120191559106574) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397517) (lf 878288799225069596) (lf 140752387571806) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 9298276011418640646208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708973726) (lf 8781541966586139164680) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672121417788) (lf 8191345242015231868948) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597603) (lf 3318163) (lf 8117414157129253093408) (lf 1597603)) (node (lf 1008911880453079196) (lf 92369446043676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728417) (lf 1112510064575086618) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121032807) (lf 8707655913298387664908) (lf 8121032807) (lf 8121032807))) (node (node (lf 86871016292486) (lf 3162439) (lf 8191345257408394657840) (lf 86871016292486)) (node (lf 3288702989) (lf 138551351017536) (lf 3288702989) (lf 3288702989)) (node (lf 15906611405) (lf 130853897093200) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983726) (lf 6493974567954688507918) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 3441023) (lf 9445804930211334963268) (lf 101715094446217)) (node (lf 516153) (lf 9371810766343270563868) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 8781316786604770230280) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 9445426601454356086804) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 8781713150650979549278) (lf 121506572181645)) (node (lf 68723839311917) (lf 12013600776) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695200) (lf 8781641045777941495816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104127525053) (lf 8117288053041151606810) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3178773) (lf 990879885126402080) (lf 1220741)) (node (lf 1026919682362589316) (lf 95668115193886) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1630403) (lf 1112511165563125808) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 891789697402585100) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3195229) (lf 8781532987974186729532) (lf 29139004497941)) (node (lf 131403519221927) (lf 139654889193596) (lf 131403519221927) (lf 131403519221927)) (node (lf 794705) (lf 1112516666074136668) (lf 794705) (lf 794705)) (node (lf 7315529777) (lf 7231970431693979353102) (lf 7315529777) (lf 7315529777))) (node (node (lf 10404369013426501148690) (lf 1597484) (lf 8781641079862801956934) (lf 10404369013426501148690)) (node (lf 2023575) (lf 963857187447603230) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 8117288043145546956808) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283625) (lf 8781442893991406600212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52231030431759) (lf 1116999921246863400) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472885) (lf 882803942651101196) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 8117206980551277395980) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 103364428267546) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355901063) (lf 3326241) (lf 9445732852826087604256) (lf 13355901063)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 126457193447558) (lf 990899682174271556) (lf 126457193447558) (lf 126457193447558)) (node (lf 1126030764565946594) (lf 127552744914956) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516071190661) (lf 3359079) (lf 8781695117560772362300) (lf 99516071190661)) (node (lf 3288719401) (lf 7084306414808068325404) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 6936606350433440595976) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 8560181040999756775438) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025429) (lf 15302418532) (lf 1153042459476590672) (lf 33537051025429)) (node (lf 16711688377) (lf 1135012667535654956) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 8117414143935113560072) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 108861583835156) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 1116999922454822970) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 98415820800014) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 5903651734897633214476) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808577) (lf 8560181047596826542106) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 8781695098869074690074) (lf 1204357)) (node (lf 106113677910173) (lf 1144040762276560998) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 999897533499818004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 8560009903114404757516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147337511018500) (lf 3350935) (lf 11811815472) (lf 147337511018500)) (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794253) (lf 1112519963132674118) (lf 1794253) (lf 1794253)) (node (lf 7449960495) (lf 81373390077966) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642887) (lf 3539321) (lf 130855037943876) (lf 14429642887)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 8559928836122088685576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8707908115977032499214) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186389) (lf 85766403620892) (lf 130857722298476) (lf 103914386186389)) (node (lf 35738222026781) (lf 9372063005305799114848) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 1044909887320621064) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 9445723839029763080212) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 8781496943784004911136) (lf 1409359877)) (node (lf 1368227) (lf 102265050841116) (lf 1368227) (lf 1368227)) (node (lf 141300197630113) (lf 1112485875721568288) (lf 141300197630113) (lf 141300197630113)) (node (lf 860261) (lf 103363488743436) (lf 860261) (lf 860261))) (node (node (lf 1204243) (lf 3195211) (lf 8560289146082511536176) (lf 1204243)) (node (lf 7315234829) (lf 123159664394326) (lf 7315234829) (lf 7315234829)) (node (lf 5436465223) (lf 16577708126) (lf 5436465223) (lf 5436465223)) (node (lf 7449976881) (lf 87970459942926) (lf 7449976881) (lf 7449976881))) (node (node (lf 828750302635278484) (lf 10201686040) (lf 1044943972181082182) (lf 828750302635278484)) (node (lf 1564857) (lf 9371909845535072895004) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 693629114774667272) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 7305631310497920057364) (lf 1040503) (lf 1040503))) (node (node (lf 8117288054694580748428) (lf 1144021518205829148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 1044933528968298504) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 8707908112678497615880) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513899808129212) (lf 8781370839695903424538) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1153009474127659040) (lf 1006706695)) (node (lf 3154452519) (lf 116558836432926) (lf 3154452519) (lf 3154452519)) (node (lf 6778691653) (lf 891816092325429308) (lf 6778691653) (lf 6778691653)) (node (lf 136355080093864) (lf 8707754992490189996044) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 83418980840616371656237074) (lf 3342685) (lf 8560181066288524214332) (lf 83418980840616371656237074)) (node (lf 131403384938639) (lf 9371648634557661675544) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1062971569863491678) (lf 14295916691) (lf 14295916691)) (node (lf 8657707057) (lf 8560136005003482988558) (lf 8657707057) (lf 8657707057))) (node (node (lf 102815008776339) (lf 13087703092) (lf 8781713137456840015942) (lf 102815008776339)) (node (lf 8120639541) (lf 9150539910550412492830) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8781370829800298774536) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284664) (lf 8560136008302017871892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 136348770959404) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671898730676) (lf 9395658764) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 59930162520133) (lf 5682263784414951669772) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106334) (lf 8781496940485470027802) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2751668233) (lf 3260715) (lf 103365904662576) (lf 2751668233)) (node (lf 10920940896786848227336) (lf 12482723884) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 4765294601) (lf 1044942872669356083) (lf 4765294601) (lf 4765294601)) (node (lf 68726792478821) (lf 8191345237617185357836) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 8191246189211708604484) (lf 7822122132367603810436)) (node (lf 4362477613) (lf 9150341751067296202780) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364932) (lf 76974940848136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023635) (lf 9530114062) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569883) (lf 16912572540) (lf 1071984262045827152) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 1008923970718318636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 882780299124572168) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 990873288056635412) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104910) (lf 1008911876090257472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 990890333842407438) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 7305604284502109274124) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 1044919782925271066) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 122056126218266) (lf 286725)) (node (lf 35736342749209) (lf 1144019867797536832) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 1071955127135223822) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8559982881516640485388) (lf 16443547845) (lf 16443547845))) (node (node (lf 83572078723204) (lf 3391797) (lf 882802289357127728) (lf 83572078723204)) (node (lf 128104984289447) (lf 16643981356) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436383241) (lf 1153029268759904324) (lf 5436383241) (lf 5436383241)) (node (lf 13429788191944845590572) (lf 8560289126291302236172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 3482023) (lf 13153992772) (lf 2080579607)) (node (lf 105564995961000) (lf 864776894657429532) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098999269653250196) (lf 8781280757807751200776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1859795) (lf 1152999578523009038) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 702645109250031640) (lf 127558113624156) (lf 51129505521677)) (node (lf 138001528627387) (lf 9297996781644673400884) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862875) (lf 8781532959386884407304) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 1153002877057892372) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335431) (lf 1157564759124410560) (lf 8117360113933724549152) (lf 1335431)) (node (lf 106113677893785) (lf 85772107743256) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 891797393312735258) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 7231916387398939181068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112159649513604) (lf 3522881) (lf 1071953475720052784) (lf 112159649513604)) (node (lf 3959808035) (lf 125356808634426) (lf 3959808035) (lf 3959808035)) (node (lf 1925339) (lf 2023504) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 6493947546356924235790) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 8560289157077627813956) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 8264979100320919928860) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255152219) (lf 6936642379230459625480) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 5903651739295679725588) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223348365) (lf 954870333855924252) (lf 8707908158857985982556) (lf 88521223348365)) (node (lf 33539064438813) (lf 846775145363636232) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689952801) (lf 122054918258696) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719037) (lf 8781713109969049321492) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 8560172043696106668064) (lf 9463472261)) (node (lf 12148088965) (lf 125354795368476) (lf 12148088965) (lf 12148088965)) (node (lf 9445602264933327044768) (lf 1112492473865175088) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 991337) (lf 882782498147827724) (lf 991337) (lf 991337))) (node (node (lf 10403094675) (lf 3375445) (lf 9445777897618454413360) (lf 10403094675)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 15972810803) (lf 7449731143) (lf 7449731143)) (node (lf 8657952817) (lf 792711605111881742) (lf 8657952817) (lf 8657952817))) (node (node (lf 32437673631771) (lf 10604339230) (lf 122059079008326) (lf 32437673631771)) (node (lf 1466535) (lf 9150611967044938924060) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 8707556831907562078216) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023655) (lf 8707583860102396117012) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 864777999202385950) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 806225706555179020) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 5903597691702104670220) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634747966) (lf 8117360110635189665818) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597689991) (lf 3244315) (lf 130852622024736) (lf 9597689991)) (node (lf 15503532199) (lf 138549069316126) (lf 15503532199) (lf 15503532199)) (node (lf 1026932878448541828) (lf 999902483382517820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893035) (lf 999876089399083020) (lf 893035) (lf 893035))) (node (node (lf 99516071190675) (lf 3440993) (lf 129754989428796) (lf 99516071190675)) (node (lf 1071961176731410574) (lf 6862900449926877265948) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 1112519965414375528) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 8560172033800502018062) (lf 958563) (lf 958563))) (node (node (lf 8043618172539877081226) (lf 14228217940) (lf 15838576720) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 9150620980841263448104) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 96766150443016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615675) (lf 8117450179329202356244) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365609119) (lf 1135002772938129454) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 999897532962947084) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777348) (lf 7305577262904345001996) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 2105473) (lf 8191237158922709663770) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548871) (lf 8657838145) (lf 140747824168986) (lf 548871)) (node (lf 53330676293661) (lf 1144037459983581280) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010401) (lf 882803943187972116) (lf 35738222010401) (lf 35738222010401)) (node (lf 108203214782563847118798886) (lf 6493974566855176880140) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 92369178402948) (lf 3424567) (lf 8707746005082144538672) (lf 92369178402948)) (node (lf 15637815465) (lf 105564793733166) (lf 15637815465) (lf 15637815465)) (node (lf 745551) (lf 13289021510) (lf 745551) (lf 745551)) (node (lf 138554371817700) (lf 9445777877827245113356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10671562903) (lf 3252619) (lf 1062957271447371844) (lf 10671562903)) (node (lf 12886352040) (lf 1116978477548273692) (lf 12886352040) (lf 12886352040)) (node (lf 122609976631495) (lf 6493893499862860808200) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 1134990678310223896) (lf 127558247841886) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 9150593972437638709312) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 8117459179931387346952) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597579) (lf 1157563659344150720) (lf 8781442900588476366880) (lf 1597579)) (node (lf 864779649745649816) (lf 123155503644696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728441) (lf 12013748250) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121032807) (lf 8117360102938608271372) (lf 8121032807) (lf 8121032807))) (node (node (lf 1216014783430647814) (lf 3227973) (lf 129754184122416) (lf 1216014783430647814)) (node (lf 1342130966965354530) (lf 139650460008506) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14832738501) (lf 127555362160720) (lf 14832738501) (lf 14832738501)) (node (lf 131407344877742) (lf 84671925010446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88520954929289) (lf 3359103) (lf 8781695121958818873412) (lf 88520954929289)) (node (lf 134702859460757) (lf 8265006121918684200988) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 81372987424776) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 693635711844433940) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 1008913529384468508) (lf 8707908159957497610334) (lf 121506840682637)) (node (lf 35738221977629) (lf 891811141637423112) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 140746616209416) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527069) (lf 7305631313796454940698) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 891800692518862880) (lf 10000375941)) (node (lf 98967322116228) (lf 139648446742556) (lf 98967322116228) (lf 98967322116228)) (node (lf 680003) (lf 12013928496) (lf 680003) (lf 680003)) (node (lf 136904835916005) (lf 8707745985290935238668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3424599) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 3154436111) (lf 136354877866086) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 999920075568562268) (lf 7449731087) (lf 7449731087)) (node (lf 7315726385) (lf 8560081961807954444302) (lf 7315726385) (lf 7315726385))) (node (node (lf 10404368998033204142098) (lf 13087604776) (lf 140750776959046) (lf 10404368998033204142098)) (node (lf 2023615) (lf 9372062967922403770396) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 7305631303900850290696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872528070710259515448) (lf 96766955749396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52229017165839) (lf 1134993976845107230) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 1112485874379390988) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 7305550241306580729868) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 8781442897289941483546) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10134610055) (lf 3178785) (lf 8707854082677108604960) (lf 10134610055)) (node (lf 15503581351) (lf 102265856147496) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 135802840023108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 1152998479011381260) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 3424613) (lf 8707854098070271393852) (lf 117110136283283)) (node (lf 26941189365801) (lf 756690502258327580) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 5239505895649074839560) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477275) (lf 15033172035) (lf 1044956066809086032) (lf 33537319477275)) (node (lf 16711622837) (lf 864793387331960876) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 7231970428395444469768) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 8781532965983954173972) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 954865384912748602) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 806225706689396750) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 8559955859918876213260) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841345) (lf 9445615755937240875034) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969569) (lf 8781641055673546145818) (lf 9518817198302440767492)) (node (lf 10625756967207516225564) (lf 1117018065000661092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862469153) (lf 135799618797588) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3195197) (lf 8560181059691454447664) (lf 1155085)) (node (lf 101716705222793) (lf 138550143057966) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 1112516664597741638) (lf 876635) (lf 876635)) (node (lf 138554371768524) (lf 7231790287708884205582) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14429642899) (lf 3449251) (lf 122058944790596) (lf 14429642899)) (node (lf 1532083) (lf 7084333436405832597532) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 78074452492296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 8707854072781503954958) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638235) (lf 756690508633669660) (lf 129757942218856) (lf 103914654638235)) (node (lf 1548349) (lf 9372062987713613070400) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 9127460872) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224768237) (lf 8560280123490093989908) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8191201133424225517600) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 10469343260) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 1112511164086730778) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 8781442889593360089100) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95667109314694) (lf 3375433) (lf 8560280138883256778800) (lf 95667109314694)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (node (lf 14832738445) (lf 135805658841168) (lf 14832738445) (lf 14832738445)) (node (lf 7449976937) (lf 6936696425724523053070) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715631349897) (lf 3473791) (lf 13288210502) (lf 101715631349897)) (node (lf 466983) (lf 8265096193911231774748) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 6936669400828223897608) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 6493974571253223391252) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730837) (lf 1134992877333479452) (lf 8781713156148537688168) (lf 121508719730837)) (node (lf 68723839311901) (lf 990890333439754248) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 8560289124092278980616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445872513900345131228) (lf 8191075029336124031002) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 999887084515360800) (lf 13221666949)) (node (lf 125356406489220) (lf 98966650126366) (lf 125356406489220) (lf 125356406489220)) (node (lf 1728707) (lf 1112519961656279088) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 108861046964236) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 46732801155093) (lf 3244381) (lf 9445615774628938547260) (lf 46732801155093)) (node (lf 105015240155279) (lf 7822122132363240767512) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1112518865097424988) (lf 5839167571) (lf 5839167571)) (node (lf 8657903697) (lf 7305757407988951777294) (lf 8657903697) (lf 8657903697))) (node (node (lf 102815008792731) (lf 11678081070) (lf 8560289158177139441734) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 1008893184392396830) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 8191075019440519381000) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 7231970434992514236436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615255) (lf 102263909990444) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 1112496869495832588) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 8559928838321111941132) (lf 15772442787) (lf 15772442787)) (node (lf 140204578824415) (lf 8117414153830718210074) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 8707908125872637149216) (lf 13356032135)) (node (lf 10920940896786848227366) (lf 138549740404776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035945575395639430) (lf 1112510067393658948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3408231) (lf 891820483728162884) (lf 117110136316053)) (node (lf 4362477615) (lf 8264898035527627112476) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 8707754993589701623822) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069845) (lf 15436636262) (lf 1044957166320730192) (lf 51129237069845)) (node (lf 12416524441) (lf 1144019866924613676) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8560136001704948105224) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816731) (lf 8117459186528457113620) (lf 17114816731) (lf 17114816731))) (node (node (lf 7010483411371519295630) (lf 1135009370007896122) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 135799216144398) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 6493947545257412608012) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658083937) (lf 10335420442) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 9445777885523826507802) (lf 1335429)) (node (lf 123705863954589) (lf 1135043454868357240) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 1071955127537877012) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 8707583855704349605900) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 147337511141389) (lf 3375425) (lf 990888681219424304) (lf 147337511141389)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925325) (lf 1153030368271532102) (lf 1925325) (lf 1925325)) (node (lf 8523735143) (lf 8117234003248553295886) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 140750642741316) (lf 7895918115861830975622)) (node (lf 11363716799950966136882) (lf 7084360458003596869660) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 8707502788712033533960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 8781695092272004923406) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230805) (lf 837755301926486044) (lf 140753327095916) (lf 121506572230805)) (node (lf 68723839311931) (lf 9372081019704308629600) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 1062924286098538504) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 8781650059574266019860) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 882793493264105504) (lf 4630585349)) (node (lf 1859747) (lf 105563585773596) (lf 1859747) (lf 1859747)) (node (lf 7121298999747529801888) (lf 98417028759584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258153) (lf 8117414146134136815628) (lf 7047258153) (lf 7047258153))) (node (node (lf 1812111379) (lf 3244363) (lf 8707863098672456384560) (lf 1812111379)) (node (lf 33538393350157) (lf 139652339056726) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376005711) (lf 15570722920) (lf 6376005711) (lf 6376005711)) (node (lf 8657952873) (lf 8781370833098833657870) (lf 8657952873) (lf 8657952873))) (node (node (lf 828746454143238280) (lf 13087473688) (lf 1062958370958999622) (lf 828746454143238280)) (node (lf 1515687) (lf 8412724189696705167388) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 84671522357256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 720657309608706068) (lf 974951) (lf 974951))) (node (node (lf 8117414157133615939732) (lf 86870747086878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 1112516660436992008) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490593) (lf 8781695088973470040072) (lf 141302345490593) (lf 141302345490593)) (node (lf 9335178535360133824700) (lf 6936768489915630878746) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 120957017227296) (lf 4764803079)) (node (lf 6912598055) (lf 117658348077086) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 12617932860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355080077480) (lf 8781541968785162420236) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 83418980840614172431630340) (lf 3162463) (lf 12617121852) (lf 83418980840614172431630340)) (node (lf 131404458745999) (lf 954846689523761176) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 1071978769118249054) (lf 14698602707) (lf 14698602707)) (node (lf 13577380159482921549904) (lf 7305793436785970806798) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 9445804931310846591046) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 9371954882630858309662) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 9445453616455050592264) (lf 123709890928797) (lf 123709890928797)) (node (lf 1121531563521933496) (lf 8707709960891962720276) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357582479) (lf 136352529055788) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697948) (lf 12013633548) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971973) (lf 5903624713299868942348) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106302) (lf 7305793443383040573466) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740061028098481635332) (lf 3309867) (lf 8117414165925346115632) (lf 9740061028098481635332)) (node (lf 11879653543) (lf 12885426220) (lf 11879653543) (lf 11879653543)) (node (lf 7047094343) (lf 1044942877702815812) (lf 7047094343) (lf 7047094343)) (node (lf 8389501029) (lf 8560280119092047478796) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 8560181070686570725444) (lf 7822230220957885309074)) (node (lf 4362477609) (lf 9297915703657241051164) (lf 4362477609) (lf 4362477609)) (node (lf 990909030104334484) (lf 8117197971152999383048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023603) (lf 990869989521752078) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 16913031292) (lf 1153049056546455632) (lf 18143888187405)) (node (lf 1531963) (lf 1144031961552699436) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 107761266884616) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9372081034554964132026) (lf 999880487445594132) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 1035935129564659776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 1112510063769780238) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 693631313797922828) (lf 15638241477) (lf 15638241477)) (node (lf 70926889590881) (lf 1062934181703188506) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 548869) (lf 8658034785) (lf 127553684439066) (lf 548869)) (node (lf 53328528793625) (lf 1144021520621748288) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 1153019920428040206) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 8707556834106585333772) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 92368171745412) (lf 3473717) (lf 107763951239216) (lf 92368171745412)) (node (lf 128104447402121) (lf 16912449580) (lf 128104447402121) (lf 128104447402121)) (node (lf 7046995977) (lf 1153057307447263300) (lf 7046995977) (lf 7046995977)) (node (lf 139104127639781) (lf 8707863078881247084556) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 3391859) (lf 990899676335702084) (lf 5838675991)) (node (lf 11879694504) (lf 954848888547016732) (lf 11879694504) (lf 11879694504)) (node (lf 1761367) (lf 9445363544462503018504) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 711652313336627224) (lf 129757136912476) (lf 51131384602653)) (node (lf 138001394393243) (lf 8412670162993851039802) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862871) (lf 9445615746041636225032) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 120956211920916) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597575) (lf 9482770506747171569856) (lf 8191147090228696973344) (lf 1597575)) (node (lf 123705863938201) (lf 86871619387416) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 1112497969947000858) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 7305703363693911605260) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3547567) (lf 120958090969136) (lf 1171471)) (node (lf 1342104577880981538) (lf 126456320278586) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794187) (lf 120958292295760) (lf 1794187) (lf 1794187)) (node (lf 131407411994799) (lf 7231817309306648477710) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428896601853558792) (lf 3441021) (lf 8707863109667572662340) (lf 10330428896601853558792)) (node (lf 12416622741) (lf 8412553052910864777244) (lf 12416622741) (lf 12416622741)) (node (lf 6241869851) (lf 7231790284410349322248) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 6936669407425293664276) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638229) (lf 963877533110681628) (lf 8781695135152958406748) (lf 103914654638229)) (node (lf 68723570860077) (lf 1112492471180820488) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329633) (lf 127552476479496) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653533) (lf 6493974574551758274586) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 8707745996286051516448) (lf 10000343173)) (node (lf 15369412777) (lf 126454307012636) (lf 15369412777) (lf 15369412777)) (node (lf 9445602263833815416992) (lf 882803945067020336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121032745) (lf 107761535320076) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161191059) (lf 3391829) (lf 8781713125362212110384) (lf 14161191059)) (node (lf 3288719375) (lf 126459138850916) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 15973376110) (lf 5302181903) (lf 5302181903)) (node (lf 7449747505) (lf 96766553096206) (lf 7449747505) (lf 7449747505))) (node (node (lf 50031738724379) (lf 10603749406) (lf 127556637229126) (lf 50031738724379)) (node (lf 1466519) (lf 9298185919634883772444) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 8781343808202534502408) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 6936768486617095995412) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 1008893187278503966) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 806229005090111500) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668512) (lf 6493893502061884063756) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711704186634616894) (lf 8191147086930162090010) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 140748226822176) (lf 10134560903)) (node (lf 11745419427) (lf 139648580960286) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276495052932) (lf 1112516663926652988) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909419) (lf 1044912086343876620) (lf 909419) (lf 909419))) (node (node (lf 117108257235091) (lf 3490145) (lf 130854501072956) (lf 117108257235091)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 1153049059969204328) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 8707745986390446866446) (lf 958547) (lf 958547))) (node (node (lf 1286173) (lf 14228676692) (lf 15972810832) (lf 1286173)) (node (lf 12953526453) (lf 837768490630152236) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 8117360100739585015816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523833403) (lf 8191237155624174780436) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 1144021519413788718) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 1112511163147206668) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 666609716033650700) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 8560172040397571784730) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 8191345245313766752282) (lf 286739)) (node (lf 53330676293657) (lf 1144037459110920259) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 891811142442729492) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777123) (lf 6936696424625011425292) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3359035) (lf 8781532981377116962864) (lf 1155211)) (node (lf 12416524425) (lf 116559910174766) (lf 12416524425) (lf 12416524425)) (node (lf 876623) (lf 16577511494) (lf 876623) (lf 876623)) (node (lf 130307833233612) (lf 8781713105571002810380) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893319) (lf 3375481) (lf 1071964470836330564) (lf 10268893319)) (node (lf 434227) (lf 1134992876326191132) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 6936615357632695353352) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 130851414065166) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569869) (lf 1134990677303123992) (lf 129757271130206) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 8191246156226359771144) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 130851816718356) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3227907) (lf 7231970441589584003104) (lf 1335443)) (node (lf 1008894837821505688) (lf 125354526933016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557105825) (lf 16577151002) (lf 106115557105825) (lf 106115557105825)) (node (lf 860263) (lf 8191147079233580695564) (lf 860263) (lf 860263))) (node (node (lf 1216014783430770703) (lf 3260741) (lf 130853695766576) (lf 1216014783430770703)) (node (lf 1342130966965370914) (lf 123158187999296) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15906480325) (lf 135805256138832) (lf 15906480325) (lf 15906480325)) (node (lf 139654017663150) (lf 8117261024846317568014) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 88520954912905) (lf 3383707) (lf 9445777908613570691140) (lf 88520954912905)) (node (lf 16443154581) (lf 9150449837458353291292) (lf 16443154581) (lf 16443154581)) (node (lf 16846135515) (lf 8559955857719852957704) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 1026927927893983260) (lf 8781695136252470034526) (lf 121508719763613)) (node (lf 68723839311925) (lf 98415418146824) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 8191345235418162102280) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527037) (lf 720660608143589402) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1155205) (lf 3293455) (lf 108862389141536) (lf 1155205)) (node (lf 125356406538402) (lf 92369580261406) (lf 125356406538402) (lf 125356406538402)) (node (lf 811075) (lf 16577331248) (lf 811075) (lf 811075)) (node (lf 128108608659625) (lf 8781532961585907662860) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 8560172059089269456956) (lf 7748434236364146507923)) (node (lf 7449468943) (lf 138555109113976) (lf 7449468943) (lf 7449468943)) (node (lf 663631) (lf 1112511168515915868) (lf 663631) (lf 663631)) (node (lf 8657936465) (lf 8707655914397899292686) (lf 8657936465) (lf 8657936465))) (node (node (lf 10404369013426501156891) (lf 1138732) (lf 8560280150977884684358) (lf 10404369013426501156891)) (node (lf 1368215) (lf 9372080982320913285148) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 720650712538939400) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872496543863466164280) (lf 8117360107336654782484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882915343) (lf 1144001176099864606) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 846775145632071692) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 639588118269378572) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887647) (lf 7231970438291049119770) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3211553) (lf 8781641058972081029152) (lf 11208351879)) (node (lf 15503515783) (lf 105564391079976) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121538) (lf 13154803780) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943843) (lf 120955675049996) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516339658901) (lf 3457381) (lf 8781641074365243818044) (lf 99516339658901)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 5682227753418909384712) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 8117459183229922230286) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521691) (lf 15033983072) (lf 1062970465587003472) (lf 51129505521691)) (node (lf 12953526441) (lf 1135009369000722476) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 9445615752638705991700) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 954870335869190202) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 1112485874513608718) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 8781316788803793485836) (lf 15906676963) (lf 15906676963)) (node (lf 8658083961) (lf 891797393983979546) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 8781650062872800903194) (lf 1106053)) (node (lf 10625756967207516209176) (lf 1117019164512288870) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241712) (lf 12013699092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608413863) (lf 8117288045344570212364) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957888517) (lf 3277117) (lf 8707755012281399296048) (lf 24740957888517)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (node (lf 1486246157188972610) (lf 1062958375723958342) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 7305577264003856629774) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3473785) (lf 127556503011396) (lf 10671546503)) (node (lf 1466531) (lf 8412499009715336232988) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 8117206978352254140424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 8781641049076476379150) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682651) (lf 878294296783290396) (lf 130857453863016) (lf 121506840682651)) (node (lf 35738222026805) (lf 9298167936022699835476) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 990866690986868744) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768221) (lf 8707854076080038838292) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560136014899087638560) (lf 1089541)) (node (lf 1008911880453062808) (lf 95667980976156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695665) (lf 1112516661644951578) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274537) (lf 7231970430594467725324) (lf 7047274537) (lf 7047274537))) (node (node (lf 95668115988618) (lf 3424585) (lf 8781641067768174051376) (lf 95668115988618)) (node (lf 4094009357) (lf 123159530176596) (lf 4094009357) (lf 4094009357)) (node (lf 15906480269) (lf 14765416540) (lf 15906480269) (lf 15906480269)) (node (lf 8657952877) (lf 7231844330904412749838) (lf 8657952877) (lf 8657952877))) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 990900775847329862) (lf 6789122479188201341064)) (node (lf 93696104730989123072213014) (lf 9298113862040845713436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 7231817306008113594376) (lf 14967070875) (lf 14967070875)) (node (lf 9298276040562678857908) (lf 6936696429023057936404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 9445795942803289505896) (lf 121508719730829)) (node (lf 33538661785629) (lf 1112510063367127048) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976316379168) (lf 8707863076682223829000) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872513900345131196) (lf 8560009910810986151962) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1613957) (lf 3227925) (lf 1044923081460154400) (lf 1613957)) (node (lf 125356406538372) (lf 102265185058846) (lf 125356406538372) (lf 125356406538372)) (node (lf 1859779) (lf 882808893070671932) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 8117459182130410602508) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83417800140907063963435012) (lf 3277149) (lf 108864268189756) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 8264843990133075312664) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 1153042462899437660) (lf 14430150867) (lf 14430150867)) (node (lf 8657903665) (lf 103363622961166) (lf 8657903665) (lf 8657903665))) (node (node (lf 120407194837147) (lf 13087653934) (lf 8707908146763358076998) (lf 120407194837147)) (node (lf 4362543157) (lf 1144001175226777630) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 8560009900915381501960) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284712) (lf 103364025614356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357615247) (lf 105562444922924) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971869) (lf 98415686582284) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 8707502790911056789516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824383) (lf 8560136011600552755226) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 8781695102167609573408) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 11677319212) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436399685) (lf 999906881429028932) (lf 5436399685) (lf 5436399685)) (node (lf 8389501035) (lf 130851279847436) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136348821) (lf 3424615) (lf 108864805060676) (lf 117110136348821)) (node (lf 35737416605737) (lf 8412471988117571960860) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 7305541231908302716936) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 8781541969884674048014) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 16644137080) (lf 1153043558988234832) (lf 33537051025421)) (node (lf 16711622825) (lf 1008922871206674476) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 8781496930589865377800) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816699) (lf 8560181044298291658772) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191075032088930599054) (lf 1144021520219095098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 12013649934) (lf 12953575611) (lf 12953575611)) (node (lf 15906709733) (lf 6936669403027247153164) (lf 15906709733) (lf 15906709733)) (node (lf 8658083905) (lf 990876586591518746) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1597573) (lf 141304224555201) (lf 6936768493214165762080) (lf 1597573)) (node (lf 106113677910169) (lf 1144050654123114616) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 1112492472388780058) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 8781370831999322030092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1206988891270258692) (lf 3408193) (lf 999895880608383024) (lf 1206988891270258692)) (node (lf 3959808045) (lf 105565599039546) (lf 3959808045) (lf 3959808045)) (node (lf 1679499) (lf 655411) (lf 1679499) (lf 1679499)) (node (lf 7449927727) (lf 8559955861018387841038) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 3219847) (lf 8560280149878373056580) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 9297969746852769595420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 8781289765007005958152) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 9445777878926756741134) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 878304192388087836) (lf 140753461313646) (lf 103914386186381)) (node (lf 33539064504365) (lf 9150621013826612281444) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 1071931485487497224) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 8707908119275567382548) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 107762877497376) (lf 1409392645)) (node (lf 12148088995) (lf 116558702215196) (lf 12148088995) (lf 12148088995)) (node (lf 9445602264933595545776) (lf 10737836064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032805) (lf 8560136003903971360780) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 3260747) (lf 8781650074967428808752) (lf 1812127763)) (node (lf 59927477755949) (lf 125359358771296) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449747535) (lf 16577790056) (lf 7449747535) (lf 7449747535)) (node (lf 7449944145) (lf 6936768483318561112078) (lf 7449944145) (lf 7449944145))) (node (node (lf 828750302635278472) (lf 10470121500) (lf 1071965570347958342) (lf 828750302635278472)) (node (lf 1515671) (lf 9150593952646429409308) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 8117261021547782684680) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 87970862596116) (lf 974935) (lf 974935))) (node (node (lf 8117414157133615939724) (lf 783713205909569566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919622172) (lf 1062947927477813256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345474209) (lf 9445777875628221857800) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872510601273245884) (lf 7231916395095520575514) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 122056528871456) (lf 1543626759)) (node (lf 11342766243) (lf 123155906297886) (lf 11342766243) (lf 11342766243)) (node (lf 125908377247941) (lf 16577429564) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 9445624755439914237964) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 120958896275516) (lf 83418980840616371454885892)) (node (lf 855780697969049742) (lf 1026904284635430936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 1112519964743286878) (lf 14430134419) (lf 14430134419)) (node (lf 13577380159482921549872) (lf 882783597659455502) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 8043492070650799079562) (lf 13087752250) (lf 14764703824) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 7822257249148155150376) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 7231916385199915925512) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 7305793440084505690132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326807) (lf 138547794247724) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671898730652) (lf 9396215820) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 64328745918533) (lf 6493920523659648335884) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099733975230) (lf 882790194729222170) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 8191201142220318539824) (lf 92919001325703)) (node (lf 11342766217) (lf 14227767340) (lf 11342766217) (lf 11342766217)) (node (lf 5436399625) (lf 1112516664463523908) (lf 5436399625) (lf 5436399625)) (node (lf 7315693613) (lf 8707854071681992327180) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 8707755023276515573828) (lf 7822230218758660702340)) (node (lf 11215908654132681343016) (lf 783712100156801052) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 8190984947447971807240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056419) (lf 1044913185855504398) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477269) (lf 17046790270) (lf 1153051255569743952) (lf 33537319477269)) (node (lf 4094124059) (lf 1135030259721961516) (lf 4094124059) (lf 4094124059)) (node (lf 105784551419033653416149022) (lf 8191237149027105013768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 1044916484390387732) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 1116998270033264704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 999897533097164814) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 84671790792716) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889590849) (lf 1071941381092147226) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p40306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2294453892b0f1e1a044de489187ce0fb44e18889139d082e3f2872125e60804049808f0122251495281f70ade25fc39d876311220fb43e3893b125a082c1af892f127e22740df8395082d22464bf87630e76024c100809103ee15bc047810d03ea0cec1f284010276257497587c706220e7449f8931124a22441c092f782d605bc71652eb8126024408681f507ca07dc2b7897f25d61cec3b187c7113a4bd6497892c8e434bcc20582010126023c0e283eb25ea1f949688e19037e06ec1ca80d101de03c44ac896506ae1c8418f927d082d4bd697982010b914bce97985b9100642c2979d2f31d972514752c09301223a947e381c71d953a9604980910392073475252f38402024c04892a503ee16e485887ed12fd4bc63a083770eb14bbe29481cf02994bb605e814ca5d7024c048810d01de07d44ac840107f625748dd89609157247c45552e98f6615a2973c3fb088a0cfc0fa52e5829a4b8e8ed883ca5c3046496fc4d70a314b76423889b11614b6e00c8029046e0f4c07c52d9880a0b7c1a781f4a5af2294453892aa5ab0804049802d00560064010809125a607dc2c7840903ea48944b5820f12754b4e4a2820912d54b464a282051275223e497888ea59f08244c352cd840a083c4e352cb880a0b7a957c55f1c3324fc95789449b8b024c048808f1c3237cc0e78dc4a59305e479452c781260f3492b42ef85de2552962c96112ee1fcc4bf52c384ca1882960c2470d1d4ae61fc92b8a57f26c43f789b8a57b179c38552bb82121354285527b8e820ddc93d52b984c20c0416f52b78e82194c3ac4a1f8e8249ea505ca1f0fea282a94ac73906b64a52506c4070d5927fe4ff8809100e27e23fcca0d0ff14a7e403929ea56b03d42b2529b8e721c4c8ea874f11934aa44644a0da5362832959c18f1eb549b60c68e009113100c9364837906e222218fc30f063d4ac63a1876b0fb54abe1018960918f249446352ad901226824e0c1751f55034e06989c0a5570c4c1e983670e5e0cc2954c92f121d4a9e4bd87ff12c121d64828874a54b024c048858b03ed49b604983150eee0e4a504c107020a282493689cc941b28144058a0ca5472284489c91512254a8639587b8a53f1fbc506529d840e271241ac83512314a6e3f887f313f14a16049831525094a6643a8905122d4a5e18983670661275e1e989d71016276294ac74f063a07ee442891083ef07dc1a581faa52705d46f9529184264a3e41f928d923e21ba936c40924d93c9e79381791eb13ed61bf8fb4a5171cbc3dc52898e5e1dac3dc5011a02239f40b5906aa50f1734303528587ee0e2a936c0930122046493652838e821ca41b68758a503499c42d527f8b9a188293ec89f110b2494442488b8eee1f7a41cc83911160cda479c92f11e549ee3918758920724144814f25830a3c9293cc70306a949de3b5870aa4eb1d0c20387df0fc21c0c939c2d306a927fe4ff880d141549c608e8354a4df05e40b58f40906b20d442e526d8b1e07fa935c3150e861ddc385526980f624ea50eca1d143e1fb44ff5267925e2322932c76b0fb90b9667c8cf508ee33da171c2e306920b9292ed25d01b1498e085813ca4c3044409e525f847609c292ec8af10b323f442c525b89ae140292cc53102bd1efe0ec81d502c60c541c686f906a91eee3df86f10f75495e18a8771072149563a3811109ae145a929c7410e4a489a928c315071549363a0924ca49f1cb43de51f387d2106c19b91f31139487e3a0921e888f1d1413485d30c3d0506378870109fd04e60a0833f0271110e223833b088549361bb87270eb9492e0d484f50ac949263988606a48f20641fe87dea48b0dd414e5243834a4906047804d014548fe09f81e506a948f621b842506a948ee04784b7009e0292456c90d115948e61b7829d246f0d2421f41b3896a01340d980a2a46b0dcc3af51cb80a2472a239c45308e548c63a09230a467023c02884b1014948c61bb875e8ff3287c50587f913fd14161b78375046913f627e86f50a0948be378870109f548b6088813ea4570dd418c810b23a148a61328622a44f0ddc3ae5225821a042c2c984a70069488e07a8500a4430de43af521f86f21d7290ec0910169486e13685cd0c3d48663928756a42f04642c784090a2e1c043ef5215812202cc05a8087010a0464202837523a121de48e8876a4270d9c2205211831e1e2c04e854d241f210c906c8fd11ad482e0e3887d80c6131c0554833906621f2904c669095520c641888aca40f14cc3855205a3ae0aa243cc91f10f1480e16580aca40302b48ebd1d710f147fe29b84aaa3fb199c16482a8a3f71c8c3ad51f9804a00748fbc299010d20c64188841013522ce48e88b2a3eb009400e8086a3e724bc44551f188f645328f7c3f905d147b61458086a3d700cc012861308e547a60918212a3cf21dc48e883ca3cb018c05651e38526021a8f0c0410135474e204876b23a5477e41e8849923a21228eec12d06a9476e48e8860a3b3218c8ebc91f1095239e47488e6a3ab135428451d38e86162c40887dea3a31d141328354a39f100c3bb838ea39b09041248034a39712c423251c986e2089409d51c78e861aa48e2c26d0c49470e314863d16c94706132861ea37f18a42e585e0a37b044428b4285852e0a141aa51bb86ae0e5c20b51b98b9618323a4c7390e91) (q (ReplayFast.packedGroup 6 0x1f2c357487191fa21c2982c91f11a54c0e2ca8597260314cc28cc7470a314bfe1bf8aaaa5fb0dfc15552fb8a56165297bc52b0f9e4bda97cc52b25ef16e42ca52f38e5a1eda975c1870a994b9e22884b100a217f423252d981264b560629258a59f024403280b2a55f031429b815ea55306b405152a78072026a952c7470e86166294ec49b24fb1d1c3a18590a3f70d14383861ea3e712748ddc6130d5941fe1478088a0fb0c6c129501f82d6261c05e92e490cf23f44334fbd8b564622764c7cf0b291e9602580888f331e643d2870a9d6701ac2394e2385be1aca70cc0490105377e24e86130d55371e47d88d89877109c21c83549797126424f8a1d86320c5c01a4a05a30616ac82f49f1826a02124f5c61308e5273e3e78822939b11dc8a649cb8536271e0998088938b015425684f508c5261e01f817d013124be043808506ea04ea496c1dd03c20d5247dc8e111f5229602b8466912312942c9488b822a145a3efc7430806222a20cc7430fbd0ed61bb829c87171d8c39d87e90d461f12196c31301de0dac198420d8126082e18a838a81a7083410584a7093e023c00c802902ce0ed44c380d3065a0c941ee80f9111204c41bc8c3b137a1d6c2b490b113962512196c3b5072a0834105809117960cb43f289eb138a27344488419113a24bc49689c7114a273c39d87630f8a1a5c3518e18938f2f2c4f589cd02ce129c24f85691bbe271a4f5c32d1796261c0b3820d0416129c24f808f139615a41198c3a9397082c047809113963acc61d81cf0b72409a4e5c0910b7a16fc4e581791d92073c85949cb811e02446e381cf1c5d0cb65e58987041a42c419689cb028a1d6c44489eb13ea1ffc4f8475b943a388c50187e714090cb606983b502ce006401487410eb60cb439381009c471fcc3ff8a22859b0b348f94bcb930e2f2c04790a702f238aa6efc545214d30ee706817920492f2e0698167041a082c253849f0ad215ac27b8ddf0b7616e42c58c3b179642c26efc49f094e059c2b580d309ee15a41068093012207dc2df90b11bbe07fc1a684091795377e858820d06a61d6c75f40d3930e059c106820b094e127c04780911c4638345e68dc71bbe05d471685690ad616ec2df8e2f2162073c0698ebe9e8f0cfc19d81fe81a7024c04887270eb60cfc19d836d03fe0de40694ebfa54e25da4e5c9c5139a1ffc4e54e23930e05c47a64c458b7615a25e5c75b2589230e4618496930f024c7e143b581263f0c105808f076a38340bb901e876b127c2538167011e388c2b58569130e083400c8029012216ec2df90b1076a3afc622907f1e8e073c27b92a7128a25dc110875b06da03e21dac20d0126023c04881771796371c717837f039e3ef41da89cd071627d27dec093138a27ac1c5c4010715388e7de817b02f2388a7dece2d02ee41f24c5c3fd087d21763a0875a841b0834049885d216225ec7de82290446262c49f89450856107c8dd895d062a22241c9897f0df21bc43f3875b12ed46ee04981451f853ef64bd885d216220044b5498782e205cc71140d381a6261a41dc90d10753b2e0e789449c330b8c4df475f8e821d7a4eac9d5133a0e9c4cc49d587520ef44ea485d841a10cc942897b12ba262c70c821b10ba0e9c4a7485d928a10cc4c584a7012602447de8ebf10ba073c4bb907f102e165270cc96b12f6129c24f8569127e15141d4907c90bb1c3c39c8433250a25743b287e50416024c0478145127e089449d810506ca1d344888919124a23a4491885d024a03440e0853f06fe1e424c5d28512ba024c1148223127e25141d481451f791c8616f826d0d550836811820b841625ec390820d04020f544c584428e434bcc10682011c321c844c5c98b041a080440989891d953866973898b841625ec979820d0402207c390c7211289262625385951312164247cd2a912590fae48f88f8841b0fac1008e19041a12a4357898b12a93a963a091fa9c33024c04892d887d708341f589612162082c2538e191d4a16644bf87f30e8e4b444bb92cd12f538664e789cd0fe6272c3a092cd25a10fae10684a7253a258496887e504160804049808f1d96251470c897b0b720fac0dd81bf079e206c06880f101de0e544ae897712ca25641b08713237649f418f420d8416080410692a512f6204410092af0b914b361bc91fa931702444c5529d8b2a3b2a4c5cec7059e42ba4c4c09301220fec08c81f4900b20144fc92cd1315201640292cf13112016107929c841b4b544b0420b841625ac10692eb100a4be449d48059d964bac106820b04024bdc4024ecb8402024c04881f71d954be604882010126081c4a289bd07f610f40fa83c7069e253c4ae82df053e255297bc37125a603c409d52eb84161dfc973c4a7093e24fc2b492e6a5a700b40158019004204449124805841625ac3bf84a7093e158c4b28541214d0836105820112d6258440292d525a6083c10689bd127624fc08692eb0275082e10592f38126024476381c71f85082e1058944a5cf024c04792f71bea06147e24381862205141c049c386220e02105c20b040212a40498091254a25fc4b083fb03ea0d3c16f89550d5e1a8c85749bd81260244498c33f067607d2390c09301224b9a105c201041642c43f68721254a25fa390c7211289229644887e5111220544e189cb0eca0e741b0870f082e) (ReplayFast.packedGroup 6 0x476c29393c902994f3e19b8932a79b148441753cba3b6149c0a893c9802220ba99fc527267d4f1e024828b01054f16062815ea733108c9cc53c3807202629b6c12f26d94f06256805509ea11a29dfc2d924394ef6142830a922b14a448a53bb80b602aa9dcd39901054ede16092a6a76b04a40988354a76717ac9d8c60f0bad4cee16c80b6a637016c05645778aee20ba983c07101714b9606280fa84e3185413852db8a3e22e296ac665058e0aaa95dc77708060e3294ac1cf25de49be00480aaa47f00bc07c52258b764bea911c07113d50a0e141829506a9485603880b2a3ab02b400582a8a37312b49d347bf81261efa4e5c10d247d249603292149247043c912491f82d24cea48ec1a725b5245601f92e4921b1c5494a490b8ce24c1a484c0471395241e39f92ba920b05c493748ef8e6a488a39ec73d2371183639e860c88bb112422e45098e7e1422476c73f23a91d3639c874c8ea31ce43a8474b8e721d2a3a7c7390e9d142e39f850a8f8f1cec3e347c98e761f223e2c73b0f8911b6225846c863b0c3c18e4321861e0c82474c19125a9229e18a931a9127229c449485f914e217a45ec91511790cde48a833691372454476487f913621fa435c89b10d5214644d88509173247c45c48cf91d2233a475c90511dd2386492890691bb249449148c1924a23aa44cc8e1113100564868014905f247441748bf923a2372376c90b0dd922f648486ec892f22fc24b48bb917a125a45cc8bb092d22364608496905f22e424b4337911a0cda00ac82f00294ebe049809103ed4eb60c980a30936057a8f2c4c723c94e9e0258464a59b1d04966438b87e60e2a961c7452585222e26f888aa4cb1d0c93252b786ee4ada452c451114949fe3a2927ea48f1d0c92352598126496290bc743242d48863a09220a4331d0490c52358e8248d2913c741244d486e3a2921aa4531d149144161812605820aec09302b9058e049816282cb024c0b2446f88a611ba05cc09101711f6e3a187da87270c541c94391862a0e423f1c7430fc51f763a187dc82bf024c0af44e388aa138a050c08f01411d763a0875c8eb31d043ac47578e821d5a231c45108c51f863a187e0819f0c64067433186260cc2310c7450c4147163a291c48c4b1d14312461d8e8a18728e0c7452381187e3a2861e8c471d14311447588a611d2238c45308e1175e22b85d688c31144230446988a211a2233c45108cd02ce04880b2814b023c05240a3811e028a8dec747237914563a385148a3b1d1c28e45178e8e145a28dc7470a3547ee22893a68dfb1bf48fd49c588a22712929c65324a506ce04781b2a39711448e552e582e202f4972809ea757186c13853a986aa04c419380f8a74f015c25684f30c0a11a29c3c52f270d4b5604892d4a74b0b4492f53a385a20d5247fc8e111fd4e862f485f90e154e7e256846588a211929cec2d90d594e6e1458302a72304bc9c85399886a4e4a9cbc05304a14e4e0339392a72b108c16b830aa72701a41aa5391a71e03ea954c08f096a4aa29c7c02301054c5e04784b5035a4c5a046c2990117022c00b808ca71b12349c5c78b0a9921ee246887a84af0a441aa424f84ae007412740b5812201bc16d80b4a713079c1aa53878a5a1c2a9c2d32f0d55371e6e38684a70706fc51a534985360d527d7cfaf03064d227d7ce1302ee3eba9c0c83310d1218e48f8862a6ff00bc07f528d86de10f2469d28d11a54df64378216a6f71d4c416537980924dde1498256a01f024429b81ed201d4dd69b98e0f1bee05bc71e5373a6e605ac0c28fd4a6e740cc0bc8fa8907f247c41f534b88aa12aa957c45100ae119286ac41521d13abe866878321a93a46757817b031a3a42757ce9d02e63aba8e7c093255d23f618a91ce91af235c47e88aea01f4d2c0af4e03a01e39ec0bd8e02a01f05dc0c7900ea5ab075c96a53718eea10629b7c06526db011c041536b8fa20b74357536187f64d840fe536986e24d9e9a28136a6cb103c53e530b811e4c2a6f9cdf3030605b40c38e009be74d940c7817b1be54d9670b81771f654d8e2d6854c871f0c541c75361867e10f29afc00505514d7600d802f04a123de48a88f6a6b708cc1178371087d4d660a8800f05594d5e26b870a938f0a3c4e353558eaa0d529a9c7551049241e48386eca6a30dfc800534f804a09429a6c02504994d2e01180b2a69305b46fe53478faa1c2a970c4ad25c1215648f8854a68b0d2c21e52e188a24b842b1534389e613b49975341908621c410b52e189e613b499848e5a5ee1f3c2c8874725c122de4728915116d215e4868856a67f02f40a848a992262392430c861123a22a2466c91511994cf613082e0871b0c541c6533b82464c3c108933990c22474436533786f20d52622c52b18894cd60329333808a021a439c89b10e54cc699784aaa5bf1d1c96f532f8ce219bc385532d83c63b2205bc091016d4bf6207821490f74bf41bf887b10ce053a995c39d05554ca61299327864e0d52992c1a90ac93b262de8ec8a6471f642ca5321809204d4147808ca63f1bcc37f87bca63b1f3c357524b895a492a98dc77107194c6622b870aa62f01140514895923e225298ac37108794c4e2cf854ca5fb123c97e531182660d52987c48d25d94c360978084a617013c051530989ca03fa44bc8fd112d211e44d8846a60f))) (q (ReplayFast.packedGroup 6 0x20fc33282bb1172027404d8147000a0ab22a4c497241a1522acdc19103b64f12a3ac5f728e956663a08656ab2f10eca00559583c602caac9c1e3046556463d385bf0ad2563e252868aab1b1c14339558b8cda19ac27984ed0e1556268ef944ca86719a4a19558788760c32ac2c1c70155560e3e78596ab031e9c2b1557f8c06093aabec603273d55ee4538164aaf3149c45c543f817a50faabbc1e3267555d60f18594aae74cec16c892d2ae310d41448302aadf00fc04d488190922202ab6c5cd08e555ae2dc8568aad3114c99855678c2e0d52ab2c36b0275558e424887caac314dc0fe555f8bb241f2427c2b500b64b541638833109e02a2900c2b5098e4802aaec6690d5d556e42888c2a39f07b48e7555981860d52aabd44502a155561c687790955554ea43857e871f1dc41c75551806a03a412a554f83e202caaa6d4970d1d552e43188792a6a0532aa4c5350a66547aaa3c665105d55163e786aaaa8715fc2838470aa83199415a82a8aa7f0b1ca9ec665055154ee1be82acaa73058ca5f815eaa6f0a4c129492580d611cc4928470aa6b003c1545203899a480aa99c4b50342028aa98c7830b5a1542a97c35b0e9554b616791e4aa570d3c17055298ad21594396876d0e15549e05e94f4aa4b1ddc20187dcaa4710040b1552189ae13faa6dc1cd0b42536aa8fc5ed0bfe1c2aa8ed43d2996214446d54cf80b6533aa37c86328dd546e2fe8252a6930a1c9a455198a52545e264882eaa2b0d540f582d501714e8e05993a32439544e1b58330aa230ffc1c6550f85b60b741aa550d89de525aa85c1f103e60d529d1c40527455426024806523d9541e26f8518a87b1684a1e5505833a540e0628162aa0312ac0b18779071953fe0e280b8a9fb031ca7dc50d09c553e61218034a9ef0724294901e8ddb224c37654f5839214a40a654f380da01bc1aa54bb895e52ea9c4c1eb2711231e06288c727895306a4b84aa918f058c0f594c089d3135428484e9118e232aa78d2bb0b3153be99c8212a9db13c49ef54eb8a4e071ca11814ca9d304cc9c954e7804a094a8f3c66505760ab48f3809ca9cb16642c994e38f9e1722a70c51109c5537e2299208a9bb071405554dba996084ca6cc8711099535e0248084a9ab04ac1aa54d380ea0d52a65c4cb2995534609c8a24a99f071c987d30f0155533605e80d8a997073405554c988020e32a63c063098e071c0b594c58156477c04c54c389661eb427b856aa3ff024c8ff54c1914e15aaa5fc401114d52f60918a24a977180ca2054b98c064f02a5bc36b027d52d62fa91caa967011405154b1896e4c2aa57d2dd27b152b604c94ab90b2210a432c85710c951fe394947ea95312bc2fa93a6a85f0124a1754a7804a5242a52c4cb039e02baa51c093018a03e411f8034a94303e439a80faa93f078c967549d816a24b4967549b8b7e15a2a4cc84b107e026aa4bc66d0cd61c2aa4ac4b30d1d524e05e817125dd524612682510c020cc206ec02f0176093418d80dca91f012c2578603051611a412782510e6a0094041812f026a0cc2a46c2b30cce4a9c42388c2a9170acc9535489a70e1c2c33684aaa8f7024433485f728f5521e45c88dea90b114425784aaa72f12bc9cb54838cd246eaa40c23d0c22175aa3fc36d10b951f606384e2a72f180c9574103a72e0cc207ec103003603f2a3dd3b328ed51e629c870a91eb4cec16c80b503c207744968285086a0c2a2f0c8f511821782a3bc4b30d164d2e3d6879b270e4d2c3855475851a014c128802f01f551ce1ff88a6a5db05c49765471907a2124a28546f91be15faa36c4e701b150b6025942ca8d71e8438554698966519e3d3868aa3ab211441e883310924752a32c4af0c064e9aa31d45128c3212c41f809ca8bf0da439a8330a8bb1dfc345545b907a027aa2cc0570c0611a2a2bc82d10561dac3f1545588061ddc3f152bd8be64af2a29c5cd0c3d514616391e4a89f203c3dc544d899a0b3c98d544b925a02cc05b806d05aa0d52a24c0b300da0d52a23c4d70a2d51164338496a887176434754418cd21a3aa1fc529118621ac0a653b980920a2c1839395061a0b4c8ee93b8a87b14842a551dd826a4772a1dc513023922c64589439908e0262a1bc5f70d1d50d639687b8a86712bc2fa868ea8335064a144ddf8f9e377aa18c04f014150be1498082a85b01ac04253fd9d921f3c9fe542b8f9e1642a14c0bd02ea0532a13c113022e00d2a12c8490155508e433884d015550860ec8163071a229c38085018de214042b5541f8efe1a12058d205016150763988502a837139c021886523b622b446893d90cf719ec2a7541990c24f62a0bc61308dd50560358034a82712947645411a4aa11c2a07c2c7281a212c056540d90f2199416388b900260aa2900c2c724024b52a05c11f01b15026a0182a8a80f23442a55405a726020aa01c87f11855006146830ca7ff12c402880a2a7fb129435553b3847a4eca9fdc19127894fe6326882ca7ef0a6418553f58d66165c30493f38a0e11b29f8c52111854fbe11d8034a7db149c0a753eb89e21c2a9f4c43b06154f9e0c5803f013d4f9602a8468a7c70c9c9c953e1892a1532972c19125c94f7e2f886050e154f7630d925ea7b714dc76453d989ce11729ebc7cf10514f560968282a753014c9d453d380964f460358086a793) (q (ReplayFast.packedGroup 6 0xdac0d783312b8e1cd42b1571f82ea37fab3ec45308aa59f24b5c96f12d600d2b8ec80f1d49262e1b9881713154d9e1b8822526cd4eb60eb93ad2e37008c05957198e4e487ab8bc7d303ca1652b8ac34b0a2d5ba6b74857eae272144471571186ea0d52b87c18501395c360248323051e0932b85c0452db9434686882bd1c995c2615e818f01391ec63d8870a8b2314cc2c8570780e200d2b82c32305220932b81c199248159b6265966cae03505c89556ff83d60314a8051e9830247a2b7ec40b07c5576633395d8adf701c490a8471038a141c2bf56f98092271ab7bc37f0cce4f2ab7ad0ff2262072e16c95ca80bf017c0e580aaade7393415b90d0a7f703149fd853924b25bc6a5084fb01f55bbe0e2840b042955ce05a9572a69f005c9a756ed804a111c23956eb8b9a1872b74c8e310a202aa249c527038e053a248c4910022124cb72837f10d25b9e41982acadcb0dfc0bd8150adc712d40d094b2adc3071c10a886f10da218c42480af01521234004814cadbf03240ea815eadbb06ac05056db830e4bf2b6cc32904995b5e0cd91ceadab069c21983e2ada709fc11d824cada3030c09580fead9f05e40a656cd858e02b2b65c28b06195b2630085ef0e155b1e10e9214ad8b12fc25e9128ab67126cad956c38096119ab60c36b01ea04f2b5fc2b301355af62fb84b728815aee128824f047a0cac385488d8cca0ae41bf8497111a219c4198151001e57cab5cc52702de05329c5c1870b4214849c556b78306027aaa1c521117e21242d094cb039a0164aa156b58582026ab59c1190a2d5ac62fb868c925f11c4088892ead5f0614a1cc54d2872236ab56c5370a1a5aae06684e2ad53078c90a56a7a5c60262b52c7a90d195a8e21496a185120c32ac0c52b0b725602b4fc1852c2b585404e48ed821223b2b4ec35b0e99534e03994d2ad3712c423155af834256bab4cc375026d5a5e94a883cad2b07b40b25693821a164ab48c17725295a3e0288468ad1b00bc00e80fea6ff014c9bf82548e9f09d494c874eab6b56d4190568b871a058a59ecb3d08b62cd2b44d1652d035a0488c568788a612aab42c16b299d5a0e0388470ad0312146d4567f86e21102b3ec1110a3159ee1a5833b027d539e00b94e6acf312b423454c982c653240af567780a603fcb3ac02f04a559cea738082ace30e6454c566f944a28e406a8a3eacdb073c9dd566b895a1182b34ca3f08b62912b33cab708b62afab32c1b501f9598e389874cacc312d40db80a2acbf134c540565da7be11825c1c3b1076e0e945c14b6796ce2da4580839716092da65b3839b07422da2878c2bb056e43c25b6c51708e92d9e5818b67075a2db2b27c3150626593a9bdd149223211dc8b24b738f464dea5b7c1af07bd2daeb2e8b7316d60e5c5b7565dacba2db41d18b68acbb0e741d78b66acb7596489a848521ed596623d847f220913a62b984e8acaf32bc23b8c94acab04340ff5653821e042c01a5641898202b263ecc7d090612245d44c7d9776121463e563fac7e59046bd5651835e1eac2b3564f835e10cc3d583dca52b476c42484cb252959362f39386ac97045401a56498c3211d2359c7450e861acab23c7a30e62159ab22c05b0151590e26080aeac83121c24090f4ac7f120c23e84891af158f6571867d15bd58ee252963989361a2aa97c7152a5d58de4898900ac6b223c4904b658c5e19143248b64ac67323423e8ca0ac631294b17c7450e861aaab16c47d08f24412b15c07308e558a602980f8ac4f11fc6d35625ac4a589c2408d94ac4f44d4b12c47d0912362ab11d4a525df4764977555980a603f407d83132ab15886241847d21ed587e32286490c762d8ab0ec677105d509602d94251079586e0bc8527029958660228084ac2f062caf89615a41e152ab09c06b08e115b629084bd1171159e2b3849b0ad9584620282e0ac1f166c109560d8082567ab05c0452bd558260db930aac0f10bc1845605832e4962b01c53703b6164ab00c04b124950a62939428abff235c2a755fd826210d411b55fb83ae02ca967c1d7259d57e625b9240a84350840af55f7826657d619280f8abe7199415655f1807e062c04c55ef82f2533e02080988cf7112402084e70316026441e8841108620bc456920d0cf61172429c12302d202f406c88531092476ca6755ed8a421522af5c4b701491a5638887488d1b1a3424e8694abd311dc23d8d94abcf09b430f52478ed6161c92355e58a6e0582133c035143a099c1aa55e38eda1dbc25555e186f204faaefc3f30f89577600b802504a9576e16e81e1016d576616482aaabaf01ac4f555d588a212b425555d3896a06b42b255d1a4a649342335227905620a43919226ab9f08a41e88440ab9b07fcae5c071243920d63898125106a1d32ae4c3d70659571e397832cab8b19a434855c38ed61062989c5212625556e0e785292ab602aaae0c52b095555f602b957cab7f000404c55bd8f9e1ac23f1c4090fc554b68ef952cab77197c3bf8690ab73068498555b7809e0292adac875110d548ea9193c4ab67129434755b1832e56be2988564ab5b0b148f255ab894a1592ad4c06d2479569e3a592a3082d50ae2dc942aa7d713e49f555a58a6e568e0cc93c4ab4300e4acfc185013156760d694b0aa7721e441f8665057622e404d851f000a54ec0b1414790f2) (ReplayFast.packedGroup 6 0x39c46628a230f9e101c50482e904b20cda451c681136916d6106808f059a1e4c73a82b51c5610c43f28395012637fc7a38de9017a02446e88097258e0f5c3d58e6f02ea26744d0898307ce0a7c1af8417113a228c97a88e72c4639c466289b90f9e204473b89a90d72083c2da4793841a12a424f86910f5251fc166808f1cf208347a38de9012637fc254849f0d224aac1eb87b30f2605d4737420d811e02441668dd1012608346ff4f47811e0b340498dff01223744194820d841a38ea765c5272d9e4b8c04e4e9b8f5615a2665c34f05d133163b387c6997307348024a0ba53e282a20dd721083530fe15982b720f5276e84389d7890642aa44bc729112d1cee39d814c92730fec220480584024ebc40248bb86da0cc244bc36d0eb922260bb837f013e0f0444b88428fdb12a424f86908f274ab44d8473b891a02aa166c793129d083604b84a701260dfc4ae8889250a4b1c106925107fe25fc4b0897b25a225144aa873b059a1fb40e782cf198a30fc6658ec91971227e162830a8f270adc15982bb117624fc04b893b0f2641ec15b82bb012e24ec45d893f05661e4c87284a9093e50dc871849f095250dc348868f113e1cbc12383670eba252c3238976924756249e1489f8952127c960830c8f270c8c19483d707a20f2c195897b12c225743b2835f07ce248c20b889f11ba1e4c3c7853f0e1e1c5c38c897712e225943ae85fd09f9248e3f28922859b24ec1af8093073a2574444820d24a20ffc4bf92d1128a25543f68105058e0b3245dc093117624e4801818b13b63cba49cc8bb02f224e40bb89d6923b24747d8817920b924760b58185200522ee04988bb123a05ac4edce9b129d2476049891d13b63e2445d49db82ee060c7d8491d93b622ec27a873502ce025c0498091123a08dc116855b0b7616fc7658f4710ba05dc75f832921d124764ed88bb09de059c04b83130952129c24f8f9125a615a448e894f12ba0e9462f82bb21ca1e6cb64868ea5a73e444ed88bb09ea088c9cd8eca9f230f149424ecb812e024c00c80211fea3f8424280851a7922ee4ed8735012e024c7658f9125564a5c21788bb01a53e460498ecb02ce024411b822d0ab616ec2df8f4710ba3e440b88ebf20193e4675f8f9093b7059c04b84a7093e024c00c802901f615ac39792ab13b63b2e765816b02e23cfa765cf2f02fa3ec24edc167093e129c2b585650052006407d8093012208b42dd85bf23a63d1c42e89db02e24b1480649dba58a3e4204bd2d313b6023c0498dff012e03bc07a84a7093e3b2c71d837f02f6257473792c70ad54b4e04b80ef25a64ba449f52d3a5a6025c07a849f012600647fa8fb1025e34f424284631fc13a6e15b8e9aa5d305e40bb92d3012e03bc07a84a7093e4ba42b2856b258e0ca48188221273725740a28944a5d3457c82e812f1b46127c00c848508c6444a969c9db012e024c04792e925a637fa974c09713b6024c0b581831d354b4e0b683291c753e2619490309d970ca404b4e9b86523f4a4edc09701de24fa4ebc32921bd24e60b881791f0d22ee159894e8293024c047814885470a8c75d81c91e110a8e0e781c720bd05260dc82272b8e070204bc36b0126023c04b8dff02920cc471d86f106fe0e444ae41498292023c04980971bfe37a418d811f1d36129c24f82a302ce05d473788bb188a15a473882211d9522ee04780971bd2024c6ff82a302ea39bc73087b30f5639d43678e788547052418d811f1d36023c04b8e61098237a4151872f2b9224fa151c08f012637fc05e811f063600ac00c80210052253c49c893f12f606bc11383cb1cde25ac4ae85270a820a8c45d885701b505260478093012e37fc18d811f1d360dac09d8e15021a071c4a240978636047c74d836b0952129c24f8093012e3cbc7fa803f0982052404c883d1082210c424885710e2035c07080092d9a02ac0568fc3038a0b14167900b13ae04ec7d881112996401496985990b361f3c10b85c9201a104c3678fd3054240224ebc4e5012630bc797836b0626129c24f89d706621bd4378872f2cba3f8427390030ad6089c2b149d789ca024c797849f003210bc4eb900309ce3f8423482470609275e0d7893e82930dac049816702fa062c0c48fb120063f4c0a4822b0b7e253c049900d0576402419587b31247217475f41498126129c24f85690e5e1ecc3d59009201a217415d89d713b5025e18d811f1d3652b47bc84c10292059c0b5817702f23cfc7ab8f87012e211441e88331092248c7a6842f1f1202ac02d8d2d015e0b149cd4f89838a073c7c485bb0465248e15982c72d9a02bc0058145054d025e0bc8f8702ee3d5c254849f012e026c15d8f8d05431ecc3484097812e253a0a4c31b023e52b401580190292533c9e1809d1ec634b415d82b31f1a3d34145860304a1052618d811f1d3652b47bc84c106d620f4424892325d2002400880ab015a052441782a1129d248e41e92951f12210c438811f005a00ac00c813b1e7e044449181c72c1d4ba618d811f295a20f49748f8d0576253a974c31b023e3a6ca568f790982253c94a8f8923b6212415b8f5725d23e1c293815105460a7c417800d01594ba6253849f0b7606bc9744e9b8126023c0488e9b1ba23ab4a56c03f017a05c4a5680d6ae470aec04f5721a5461d32a31c2b328c5571e07784a7093e)))) (q (q (ReplayFast.packedGroup 6 0x1294348544ba8960d3c9d1c06f27455f06038921503ba4e8abd9c7450e8e01c423a503383ae058280ad03302ee063c80a50339fb605e48774f418bee0a34acc824f06265eca79bcf41031e062c79b4f41a06606247a057bfa076063c83757bd89ae13ea280c1d711d214c40cb925902c2008c06697bb071a229c28056e7808205dc1bf96e7013d5eee16a81e101710a5614a808aaf73149c2908d40af6f572c16a82d12d5201c414a847308e2022c3a291bd0e124772bd9d7b305a20b54a2497b5886a0a5c18657b3a43a02dc183806d03c20a129b7c12f26dd41ce25d84bd1b1d045e16c978d2bb619a4357811706121c0c21d84189abb356c3618d5ca0d716742d490729e8741ac0c58f428dfb1d1423a4295ab960b5490a942500ca0a6414a847308e21bf408c91d0924b114c0328091143a2492a44c4b329115ec66d597af8d8636b2bd6c1852879160e0e28582af5719a498e57a9856e35d2bd3c4bd2f4b14a441757a3a2c6121c6ca55178a42199ca8b57a185125e22bcfc4bf0976454a7fcc5270a423fe2bcec5290392053abcdc45b0aa15e66189831507c15e5e18c831502c5044e089810d2c51468e2d285af23455e5605981e727455e4e0f680b2af230124492578f818a066c0298329020151e629d9478adff024496c819d2dfd5e360f180b6af17007c019824caf130c8c1275787818a0592bc2c3db032a0e4aa24c92d2891045e16c8669273a4efc3578307061202dc08b840906de4742bc1c5c70ad15e063a3811906a95dfe1ed815507c55df63d495c2ab331d14acc577b907a476ca7f814aaef312cc3d981af18895dde21a830caeeb04ac9b75717821a04eab7bc5d90efe1a32b78c329049d5b9608a96f0a7f706449fd4889856e2222aadc17b2ded53ae265955aa94705bca75541980865062a06c05329454ab615a940ca06b4ac481a4ecb8e2e4ab2751c2fd1d452e0e0bc8eca96d32e0c5b455918966564241ac365106948060319200a8371254a0d4bdf86b62f7ab69c5272dc9124e0b784928f2748643c956b78b7a5c5a248c0130921589e01c96b6abef11f4b1348538076214aae7c0472bed50ee1b395cea7b301cca1d52d5856a4b52486c04327b10c3e187890c8bab1754baa425d8c520972b68c0472da1331602496d287e30fc466256518b7e5942af0c1112bc14f6e0ed93daa67f05d499f577383e6101c05c5609896a5822bb8c81b25995a6e028969aad1f12c4b4755c98e5e57229d9c66f2765222e3a3888aa56f1c9495b576f8f665ac2bb6c4b30d215dae33382acaed31ecc3465767a3b2054a3ffcad1156a1ffc56942a189660a82bb2c42f0619478e02491e28207040c12756e7908a199cb735763853201242fb82510d1a1e9c012975daeba0222bb0c10d03f95d7e29881970ad15d76966865c85cf0fe4173575b8f665d02bacc29301155d5e290857eaeab1de43395753907a22fc2c057518d461602ba3c0532e8d5bc608885112de15d3e0238084ae9b011c09792e4941b283435549b9809226e2ba5c5cd0c9e4702ba4c5bb0ac95b6602996d8a95f0104a5795f0ae8f0ca497493b52c515d162fe88a4ae8716ac2a552d9833a4b62a8fc52f2a3d5d0629881a30ad55cfe0ca838303b205729ead73f010a4f54043573f80d2019c8ee828301155cf62909616ae7719a4356530d808e4c32b9cc12f278d47b602491ecae6f18249f98592ae6b189432c573386f221728fbc04b23ed5cc6b6f8354ae5f011c9c8572d858a4c6ab95c0e500695ca6142830cae4f045423a5327a5d24c9ab92c05b29955c86290854ca633115498c56e9838a02caa93c1692a4d53360b494cca6631c9c3ab455388a213b42a99330ad9f112c29084c3105d5a7602a8464ab3714dcacd56238996550aa2cc4af28b1583e0258462ab5f12d4ad755c7839a132c2d085212dd1569e0b08165018a070aaabc4cb015552b62909516a84b01949df4bdf97be07eca9753ef896e028a9cdc37f0cce555a9bac0c502b94ba6229807527dd4b4e088813aa06b1f843ef83fd07bd3ed60498fb49f533ea40e790348f231d943c8478f8e2e1d9433e878ea5a305c40ba8e7ea58f024c04792c19be64dd239ec73501ea544a0a4c0ef0291097612e869f0e794ab61d986830f1d26262538989043e165294fc7110c824a161b1874a8ea30d8c32387508e4312a4048872105c53e4608c81fe824b041c0924f89924e244c3a64f47901242c2751c35d0c8e1c5440495a69bff0ffc16f4bdf8e2a0c725edc81d06e63a92511c0ef0275282607781b89407024c0488eb506fe3a8a4f2c7152d3926fe015801913730a2c12849a986fe33ca4c6c76513851f1e20387e08ec71d8c3e3495587fe0e4a451c3ff0d5d1e4e015801928fe48c412943378f2636ac04b802b00320cdc0488f0f215e0b8c16389548f27127c00c9167090a122488d91970bfa11922dac4c1284a4f0a19bc28b04990b360e789be82a321dc8ed82ab054e12540078150812f025c4a7420d91ba244204bc2cd011e1e4c73a80971cf21b3c7304097859a023c7a38de9012637fc253849f0b6a025c0b3816902ea3854a4d8e6e812f083404782cd0f2639d42da88a307960ad471584310fca0e540498dff1e8e37a405e80911ba22f6c5ef80970d02280c4c689f506be0f9c14f841713ca228444e92f52c46) (q (ReplayFast.packedGroup 6 0x3beac75c48308ee1214c758dab229664cc8cb58eb890a0aec02098eb325d64e6457885901c164de3999512b26b14a4a229492b2670a34c98c04927a164bec848d14b25b1c043da592b804611c25dec42f2d952eee5de8bbb06a964a6a69851308e9649e08f80e0b24b062487552b3a5663e52c91c7430d6164860358082b2370ca4c8d591f879a058a00ec02f003a0402c8ec189031e3e6ac8dd8792db164660a89000a72306a49c85917a7325b2ac8ad3a903b24b62c88c189013d6056c0a95973222120cc89d90f32156446bf5990f80d647b2bf5d7eb3215643635c9196b217458c23c9134b2130124145808700d663bac83c7410e8620aac82d589254d6056c0a95972f456406c808236a7bb0b4c9ee5903a79220f2939d39524e564060868232b1ff0dfc9f65815ab2e6052c7ec3af14f163ae16798eab02b1b2cc0a58fb89063c2ac7cd15f09ce3de2c6fc61331be58acc6e8284b1ef5b7c14258f5899a63ce16791d5a3aa026ac78d47902c963be77d98ed88ee3bb29e6c4cb279963ae26098e98136211441e88331092628405658e78d7236aac72c33d05d1638e8ee9404b1c317ec397824eb1bf184c4f5865b2c5601d43aa835531bb0b5c3e886b0b1b71ae4787415186fe05dc0a8945ab1b309cc44f58d78576026ac6ac18526c5602e0b581c930154d8e3c19362b1a714c40d18568b1a334cc2738db2afef0ca4bfb5803833a600ac67c17101315e46bc8909b090a120c6b298cb21556336aeb987281bb006c06e57f182e25464a2d41e180ca27c4024949f08a65ecc7d981e0af235e44c668d892fe25e8ac66c0652f22459436691e322c55c862d09720af2311643699790b19701948f15791a6f65a246609790b1930dfc0a858c780ca27c4a4e58c58da660b2c61c17702d640e2c60c31b049d62fe11c82a8b17b065cbfa58bb87ee62e61e488a6b16f06a42b358b588b60362c59c1970a6240cac58cf7f22ea24547fd58a9a7124c1ab53c16b2d4e62a2c57c457047a00d2c56c31301fd62ae2988164b15305aca7a58a78d3215f2b0ed61d0a99629647c87c4b1470d9c1aa54198a4e5062b08c04f2db957ee03884732b9609b4b0853adabf64eb2c50c00b2a79627e06384fab13b0dfcaec589b8d52195a41ad22f072504160828834b133141c0e29756abf7005cafd58978a4e139c0ba854ab12b0c9c07e58938a321662c48c5271a79623e3a387430b2d4d269a491dd011562363c5817b0a9949964099264b117075cb0258898e7a0cc4397856683c3024422995cb242a0784496826704da621e445847493e301244f858858a4e2232c41c3f9087d62061fc82e0a0fb08e483e44118822416ac33c4d7237a03e2c0dc16d30ce4ce699c981ab0ff1aec8b3587d82463de2c3dc1ed0b2561e60179628b0ef1984262882eb0eb0ff43f0532780a64c9ac39c6b9215d61c62d590a6b0df1994b67586d8ef20e42c35c61b08e961a60b6986786fe5e72916c88b020203ec1b5922cb0cb53ec3855863847a175ac30c04f3085617e2ce8d54aad714acab5585d8faa1df2a81c02f04a917860cc95028b97172c2f0860cb0b71d54c2758598f7a2092c2bd5d730ab1b348b15839826660e2c29c23b04a554ae1a5952ab0a314a49cd584f8f9e16e4415584d90f254f2c25c0c90069612694c874ab08f0c4c18b8252b08b16ac859584383620282c20c0470256030c07d583f851e09fc1aa530981764c22c1ec6d31c55607627b870aaeeb066c0b149c7b03a271cbba583b821a0d52c1cc3272c51606e0e4981ab06f05fc97e5835a7124b620fdc1fb13c960ce293817b111960c636586b921855fe629397f8a18b1b2c36790c4b05f1b2c85551b58d8e1b648da5775aeea07e2c16c6d9232960ae08c81f8b053169450255679212559c239582787fe0b82c12c23904a56076024806503e260724e3c04900ca271c9c458238d8e39dabffc049051e5ffac10c02f0499607e1949664b03b271c1aa581b82da4bf2c0cc2dd260d4c9e048819d25b2031408081e703d64c9a6c4c4591b1151b60b7803d024602f4a36571b83da5c6c0b25817911600d2c07c527301d60562428da6b0270b14ae54d89acb657a46c4581186520f6ac07c16f0a95603616e81f30171602e20a85a704296026b6794078a4216840c084e7280d095e1408256b00f03240b2580588ee3952c01c5310ad55fee33097fab003185492f57ff864e0932bfec4e715b915fe0e485290afd5fee29494452a4d5fe60b6888ca87b0604a1e57f7818a066cb14543d89ce50f2bfac53102c1554e29085a12aa55e1e29b9786afe70ca409d57f180e211cc30b92232c215fbea9484aaac234854b0895caafdb120cbf5c477228d44ee89d8479090e362289dd13b08f6366abf4d7a3090a5f9e2418da6afcb060c10a56ff8a625bfaa82c5312a095f8e2d697e188260852befc18303123cf27d9c09100ca012450e4f2585aa02dc1fd8308920b2414792817d03163eca792c9051e4a3cc2a7cc24b29f15f7612792ab06195f6e189831704a95f661448327049d5f5ebcb8163019a525a9b9c0951be64dca563cac70c5a2b22beac183031e414abe9c1c32f0e06fabe8c04102f25f34be7d20f013d553e036954eaf9b149c0bc854caf9702e40118164af8f0ca4be357c9856e35dabe3c1a72f8b10bc1f157c38936) (ReplayFast.packedGroup 6 0xc12b2cda231cc2688c23595092cb268ecd20913b1af56906a848d9b272e1ad46ce5a3f83da02e2d1dd659344612048b15659b446683cd1196591ef14e7e02b939eacb368ec0be8123130e210442b9a3f0bfa5962d1fc03908d65964146869700ae119c27280e10636094cd1ec23d04765cd2d1dda2320a168e635f8e72b46f500418382d1247968d6bd0938932a568ce29b987ab4631afc6975a2f8d7e369ad11c477344568b623f8cfab457180c3465a2388fe688ad14c6b9344f1afc6dd5a258d7e3602d11d509343e688635c8da8b43f54249cb8d7cb1a712ccc695a1d84e6651aa8fc52d2a3d686e3d3868cb4331ae473a590b8392549c294990aa3cf0df48f35a178b4a67a2d0ac5f508c1684e0e48914b42317d4bb45a0faa123652d06c1c90b01682e29b81ed02bd68260f69786b40f149c0b79362b40b1e2c87443bf8f0a0efad01c00f055d6806a22942884eb0d8c13a59ff8f161542cfed51711a25c82cfdd5e9220967e63659076b3ef1b2c8cb59f5a4764462cf9c6bf228d67c6a4b997ea79f20fc4c38f62881b10349e759ef8f164372cf6c37d3165678ecf19526a8df14a4a3792ecb3d711440258a1cb3d314a40e4816b09925a9c04c8011107a22fcbd386990b01679e0b88ff4b3cb0f6c1ec87b30375678e2bf88e390d6238acf0c17d1ef1677e088851ab3bb0ae4ca45381a702052acedc48308f2322a5e4cbc9178e0d52cecc04932cd642e43188df0b015fb6bf6990a9d1312fc25e8e88b3af38fc0b68e1ab3ab05c47ea5991830a6642bbfc3e32efe06eacd5c6c323393d767ae818b33555dee00782c52ef53cc621d85bf046d3c9e7938177031e3cc2ce9c16b030a3fdace8c16502be06541c658d38f66634a3d8c5890a2d1e7e3cf87b0a34716ac8d159cf8b5a45aa79dcf3b02fa05ac7954fad830a3dea79dcfad02e23cea93cc6f924f1673696e8c12b3970dc409d59c988ee3232ce3c165038167160d399c386520f62ce0c2b71a9166fe27780c701f54c9625993248207111c08158c38296053c007849505593f66c618fd903063ee21dfc413077d66f6cdb935cb37755840b159b989ce461ac93c28b269e093c9e3831b324d647e127935d323d66de144827d06a949be0ec8383317918ae519862b148d43b60e3926f2d7140e681c8183031e41b281cd039030a43b2cdac3c702c92dbe1ff8b6ea1e743cc36190e8b36706bc21787b307c65da412397649db7062476d59b1851a17dcbee96b0b35f0c14cd1c33d334566b6127935d2b66647acd5c18921d93d767ae818f1f2d66a61bf848cb1ff071cc7f59a78d1a1a3ca20830d060e19ac5ed91c50cad66960bb8d3cb3470cec17459a1818a1efe0c88162891f1efc0af448d891a123c9ac599f808e6104080831906a966761a882e8b3371a343d7954cae9314ac0d49748af9f01040c797cf26271e1c989599983923aaaccbc1e906a96656252856a9e3312fc78c58f58cce63d29c8c0472721664e3128656b32305ac809598f8a661662cc6d06d02f23ee2cc2c28d3309662e0e396b8b313229c34643cd879a0402cc3c12f011566162fb96f0b3071e543855981851a5d92cbfc7b309661a4acbec6fb09f565ee0e6887cb2c72124cb15825864e6092a74c047010e53a40455979b2ce0c1c18683f9247a59facbbc6b921cd65d6a3f885d0e4a094acb9c3fd0d5d65c63cb8828b2d75f7c86e596185a66582c56c31931593a86cb58ea0b2df066c9e2596d8e8a1d0432d58f5808263d2cb5c2c5328d65a6218830cb2cf0c4c18b824cb2cb10c4a005963a5b2071443e596185ae0d52caac06d07f66552cafc1c7329165760b180cd0e15656e1428306b2ab5664caa59599d4a2174393856aa653014cc23802500da4ca2cabc429061552fe96c9505297e600acaac25331470c4cc5153a580e209f430d93a4a493014c19496f12db200bc11e92490201654e0d1935d24b1654604d883d23b6211441999491fe9653e1278305086251faca6c7552a1560060379800b29705dcca4c37f2be6003c0a5594788620c12ca2c11f2fed64663c2942588260f0a14ac10d026d09c6138950904e20a54ae5992e852b09c4a84942504e20a54bd1542584e25424acb828d04e20b64162942500820aecbb290e9328a3684c8c847b03ae48548a05945890a1ae46e1594388764fdac2cc6ef0df21d0cc2c5941831e05dc7fb57eb8d7255c635a9162a8b7545c0c7945aa84b1b3ca1282712fd60b6405a95db0d9232bc656957128915fae36794250d6e1b248bd41e1a42a07740f057b78a5205dc446429589061214bf58cbf197a369c14a81352f811d3e1b1874ea84b1adc13897b7325e5094ca057b7af6e488cc9d5941a2ce64fe23b914ab27b458423b9144b277459c2428daab25f57a422c9913acb6362ac82d161090a3692c75c42f060547c68f88daca5bb4f9c96e890cb02b6054c7584791b1563ae6d39815890e11ec8a351f98c26505cb1586ab141a145c38084189b13132c4174d13858a4752138d8eb1a266054c828d8923da4c848fc806704e136261468d890c2647ac4f5865b002e6426a3f824cb1d7344cc0a848308ee12143679273a33236b4aeb914c84e30a649ca8ca519420d549c9927304e1344ec758d1322cd6416c8997a29a2763acc82866105760104c7a99091a256416c7582bb320a))) (q (ReplayFast.packedGroup 6 0x4c9e2c480b2a4b74374161916900e211cc30b96830a26114c0488a1d2f6619d491e95190efe1a142ec846708ca493c24d87cd28da16528bbc0712f252b86ab88211007226ac4e28ad90b862b84ce9846d24b52b8623690dd0306026423690dd0d2e210c90686b715c245da92dc5c3037e290a570c45300e2015404884730c2e2874bd994569357084433086750d2e542492d84b91356441403897b30cea2b848af8ca12d0611ccad081850a26143430b8611108a210c47d920d264e3fd4293936322d248f4a7a95190b12161c983882505aa4d52a7ac77f0f32153c86e845b2cd54c9e22980910a6e07b4bc39755095526ae33085c315b24c9c88491072b42061441e884329ea52b490689ab2716066c86e53278cc21124c82915f2b4252b441e525ba64e496ab35c2c30d09546641688290eaa1f4c1aa5327a64e01c4bd9968308e6144c28686170c225462ac6c42910b9546635b8ca122d22dce91e85b916e61c2c3e69970a64f00e4a8493271fea05ac04c883d0cc2563488495191fbd563633099052a323fd2993d2d903ce541418a97b32d06145c2779326a9eb476ca7a9519295a3fdaa8cd1db29ea54628bbd173271645daa7ac449002253d47ef4adbabaa145c380958c84231ae41084ad9b29a45824c2d4470ad522de2e8861e84230844ab848b580ae00d2350c51702324852108d5091b2a3de41088e6089171ccc385421180ba44d456c812302fa261c42188710916132434b86b70d425f7ca84813900e211cc30886172d065ecc4c3884310e2210442b883b02fa048c33a91610a1a084490a858f03da06ec56d42118b36024429595d5116a00ec09180e101b20c6c05d8009017a01f4cf08273042216543e68672916b166c27284ad2cd657542b185f90eda32843854847a2e616848bb448b80e22b64239860902fa261c4218871108a20cc47f884702461164330805d0d6e652445b8213038a02e416286a50ade189c24588b505764bd41f882aa916f048c02e88b72a1204e48af97931fea06ec2938985118522de2b786270a7e22da108c1c503da07cc1088c292f02102c3aa837ab3c340040f681652a4a165245bc48b116e16c2ca4d94922c165462fe939eb293261c4218871107a476c0be9527329165362d0915eb2931a5cca497dfafbe084aca4c07108e6185cbd9859b194245a47fa9457a8ae545619f9794a8af01c4bd9923d2a2a1d54a2b882b05aa102498357fd8d96369abfcc489222d5bf63658e7295b31ae456c563d83023922a36d94d10554cae18d96fc95b32b6492dd10515c35424bd14ad9aa12365473082bb15b12b7627e8adc95b33984b2d910515b23de4a848ae1024604e427e97fd22bd2b8688280390136210442b925b1ef205f401c812315c21adc8b44ae180e211cc1ca86272a121eac09c8ff52c7a02f432680d7061e2b8292dc07108e6185cbd980390136210c4388841115a211447d828d0cc214c40d19797346a1764342845d0efe13942b3859b33c22bb4bef807b04252b66a848d952cb6437415c932b15b2437492d97df2ff2379c7228e631bfa50a4432946caff3437401c9950afbf071490a532ba1ba0ae49954ad9aa12365486e82b915b1496ebef817f1bcd2b6686e932b03723ebcb2d8ad91c8a3f7c01c962702a2211441e82c51066476c98381c532912b66a84828d2cb65a0c7d7803d1cc2589c422884111f622b435b91692ff21974af0875330fa496c56c845b15a95fe622486610bb21a1422e877f09ca159c7bc8ff50b725fc48b0532b851a596c03897b3242a572c0e282c521ba1984730996b2c4e211442188fb106621c435b97f90bb21a14995987d04215fe632e91690eaa3284bca50758d7e41d202ed50900ba354423f805d20a12ec60cc943080bb01745d895092ff2683cafb95090d72687c2fa8da8b43f015423299ef895e36a2bfcc05d2ff2542423b86b9343e360ab26c5f32c995fe602e95092ff235ea914d2292dd6669e2238250aff35424af4405d80ba48cc23f805d17620134af59843036611ec262844b220e437488697f9286206647ef405d88fe0172c3dd599292d5fee06281bea88b1afc88b405d88f62ec402e869700a65112b4ec6032cb312bcb4e544588d612049cb910b051a17dcd1e8250a2f313c427c954c80bb11ec5d8805d2cb25114bfd910d08da12048bc57fb8072199c262844b31ae20f441784812ff611b48b157fba20e545c29391092dae3f7a91fd23f2db15966722846d0902399a236c28d0bfa5bc202ed0dd08f601745d894451cc20adcbea96270902211441e884311f648348b284c50896199c417851f11660adc8af95172ab61e2c34285d922c6014c14686590c1211b4283910508ce13942a88ff522c2166cc3d5445938a441289dc28d0bee669a6d0c529288a5e726cbc47708fe35f25d8d659246648ec5d8950908fe11dc35c8d8297635964a849233176211ac89d8d7b0902442a5d8d659246654246cb8bb1207a11ec6a74d97acb248cca848f6108f634aa5d8d659009e0a34cb395b7096a48cca18923b17625fec8864bb1809e0a34cb395b7096a48eca84847b176236746cb866730123664aa786b733de3682bfdcc6d220e5fecaa799ef0d6e4442cf7c28d346d5fee0b3844b22125feccfe819f33dd5fee262844b221a4424bfd8fdeb1130dacc445a23a556) (q (ReplayFast.packedGroup 6 0x2efa0a1cc2d2d4e0304602816710a620f44248143119a2eca4a3c51f0b565872466c4c1062a0c6402d85b52636532c0e282c50912059425285371926336435c91bb19b9050e5df805b0b6a532c0e2814290a7059c4c393c3013a2e845df819b05862e923b4c315063262aa0a1c315063230e4d1d8cda81835a9c3b4884910a6050c26080c1176a016c60093ba8183050c5ee8853119a1da404784c10e061bdc19c8317068e0c644a38199033e04dc3de898f00b2018c02d8bad08a603024c7c849062a0c6405594cb038a059428f85371772319466d8c1b0cca1e2c091898f105d251e0a18c2c919b30145d193ff34891da64298bdd028621b44688769180e23345da8485091231cc9738cd0919b30b437b87090332067c4a388cd175230342428ba0975316ac5e18c7723d22ea25e1c5ab090a139c4d58ba4919b32042428bbe8ed3214c5ee808f02861c0c37b8045282a30b460281670332067c3de8bc3178e23343b485ab11a221b41898be518ee315c109878b1356035454e4be58b5611dc27389ab18b52f1e648847718e52f0e37b8709128f13fcb4d485397ba050cd208c2c82872f0c5ee8343068e050c0fa81c7098233044a38169017a214c2d5852729465ae4006886723b6125c4688bf094ab0114a0a485390a65a9c5da485390a61214272969b18e5251e660808f038e130438186f7062e0c541898319178e01144a4894714ae295401a80590156212c5fd8c1930861ef45f28c6097f74c1426085ab02de149c45c8bf18cee15325e3cbc718322fb45d04bc7838e13040268bf1176a16ac0b78527178e21b446882130a96047c27298ac97e332dc5f6c4c1038e4eec425930500b616ac0b7852729461534008867711712f961d18a6497870d0c1a3814303ea2f74b048be5038e0c5452b4b5d988222d46268bf116ba2f745fb96a717852f961bf8c5c978b06d4bcc4bc382d6071c2da8bc306860d1c0a181f5062a0c4c5188a5706fe2e940da99e514a2102c218829f178216bcb704bc397ee13045e28bc2978f21248ed90ec978b000400180370082528c63e8c72978713040b58099107a21248ed90ed196d2d765f88c4d188222d45e28bed16ba2f0c6168987108648340be81c5062a0c640b28537178e2fec5ff8c0b2e412f1e28f817d039a33342d58c0b0a992f0e0e2831506322f0c5e381cd02ca14dc5f24b5d96ba2f72605c77f2f852d765e28b5d180f30b4602c343068e0c5418c815d2ac25e5a5aec98710864834438817d01a20d141a18315063206ec0e18c0502ca126c28f853716ba0ba4be183d506112d761a195c50efe1ea4bbe91a30b8a08542a68b5d0fee335a602c09302fa261c4218871107a21240ab8c050cd252146378bf7098202bc5e98483058a46ec65e4c0598160c541898bfb180a16ac3618215180e102c3d483da97db313445a8c4117e22f1418a8319185a14c40b281c517da303a60ec2cf0cce305e15b91d4981f2f744c3883d10922fdc605c4c1015e0b3c6634c09856e63d25f6c531012619a4bce95d517a767246374bc5862a2f4c5e2950518592f16259831506322f145f68c090982024ccff853102ce068c0b28c0b038a0adc04e883d109221f40578c0f059e537c60e4bd397ee305cbd296a733c22ea45e98c7318ee06142da59e1895e015423285f534922ecaab1d56310795e9622c97a5339230b40238093282931f618b83130c060952610c1c52f0d2fc645a8c4117e23132600d4cb038a690a5f8d60b192e582c5d9848918fa30845f894b5180130862d584c133c231dc9dd884b109a218c43891e9181a01349f781990362308462b837f092531f62448c7d33c3472c2fa8cbc98fb582c63e8c7333c206ccca44c77862a0c640e281c7039a3084d1d8c76b4870c5418c8c3134763332cecc28d32cd546e18b83132a355a9e14599d8916b3134b53845101220c5c18c9a4300e222d2d24c489197968562579a14b48f5e4c0dc5a43b48611fc64657a5992e31bab53d6a718995e7625994dead4f31bca848c97890a2eca466cc0f08ee30323b4cc9708ee32022bfc4b52b6d03060278034817f14a40e485a5097a00e4cf496a702d6004406080bf278620f442191db117e5e94438979d0afe16043b4821507ce1fdc3e2847f126623342855a45890a3082b9dc2d92e75690ea848bb2a82b0c5c18c8453282969060d099feb47b114c18b8319008e5052b8dc5372e3567ae03299eab47714dc0b25a37834667fad1acaa315360e5c5575a1f827e03e2d07c0bd294567fe2989796b3c306dcbccc7b32f315b4e02082b7013e5b9c41e800f23b65b4ace9c0fb06d60402a2dc2b728b566a614685f72d620f5c1275971896655343d6868cb29b17cca445949851a17dcb58824f0cba1eb445d5817891239cabf3c4852ff15f7e2449184aeeb5f9c6be566b80e2114c048966aaeab0aec04e566bad065bb4c0b55719afe120c6da42118d720842a7ad23d10552dce289850d0c22185c5b9541f8bb2507c2b142118422017489a42118422683aa36c83d2c194d5603897b304fa0a249aa545790da084a9b1c5d909ca119a92dd1db057266a4aad4ae1818a0e1cbba4211842239824d5c18733fd084610889ab15c2496cab85355aa1602ca993c605243d496e4e280712d064c9c01c917733a6026442288fb00aa11b433086b724b5) (ReplayFast.packedGroup 6 0x2e0616e80b896fb136c26c81628f1f200c1ce841725ae1e3a5bdd63513852c7e189836906a92c6e58d839f07720edc5954b1b963e2c6c1de8b84963f0e9c1d28b1e96af105c951952e96a72d4c5bd8b550af62e025a9cb7d16a615c45ab4b7d8ae615d45be5a5187320ecc1d58b84b2eb0cf41a7813eaa7712b4a9d57e7809664827acc18502fa3d62a77c1c929dd420615b9080a93712cca4d5775afce5dd2c00c281300146d636991b4b0631b4cc1850c58da64312c14c201305141ae2d5906aaf835eccbe055d38b76574a65bc5ef196d548e06295228ed348ec3b454fd8a6653f2b00c8cd2c01541e39397bc99630464cba4115822a541a61ec0c1187915665dc8cb08aa715642a95747834e5d1aa80c0932a015aeec2396baaaa3014caa85529894a54a2a07c2b5281d693e3b984aab49b0314a918c1ea51f4a3ca6755bf809617f41498467049e1cf43d25543aa86571c41e95bea5cb075c90a524b8a62015427a92d92496088497255d38a56574ad25c4cb109220bc00694cab49302d4aed9448a9df549c2d28169024653baab3c06b2acd61de2259876a79305e426681c7279220f4acf80010006528a840c2bb05664202d22c06b052617f43d29411a8225b0ad21c06b23c5690691d8bceb4771f444145a0f838e2ba2ca6c5e7329932de11e8619196d68163d397c3293567fe0d29430b2b74efc03682d91e4a656aad4d3bf016a56a2cf5c9eb002e2a32cf2c4e53429678650682deb3b31c1437984feb3930aecc79597dac56511acbac589288d63a63c19a04a6434c8414991f532ea19722a4c6650a91633e543867d150562b622d8a7eb1573efc84481cf1d81613600d8023010d610e20296548def2da437b983eaf4b177496e579987f2101411a4b939c8e0aec88c47ff8ffe1fbc3fb87e917255e5e84390a709ce3d32ba0c45b222d5cf61a387090a2d22c602088b108b9220616388812d991a9e353826d116d2b8629d8ae0a5db00fc97692e3319d5c1e0be9291130d0f361e69740a9371e9ca4d56e1af8615a2b5cc2d927d15a2e035956cacbf0b0416398e8ac67135c238561dafa65792ac0c53701265a1aab0d58b2ba9555e03584732e96021aa9bc0410892149ca9b553b89ea5d22a9bc82f107a3192a90c19f201d546e0d89240a96721fc46153e1af2607b4b8d806f304e02da9ebc139144d4e460f68594a6b3487c41353438b7a4f5a8c9c951105d43ce9a18c849f2b1ea4ae24f4382f24f0a6fbc039013d33ae0cf930a99cf12ccac045d384d2174c3104cdd813a211442188fb241a4f8434243cd836a03141e6950499b713d49c84cd9808e4f5266bc7272a41307e27e80c53072024c5b486f7245e01249c98c1f01ea04ac1aa983f0476094c01a87312631307e27e80c5245e5284bfb84fb09b25a2a5b4c6ef32f91bde38486f709f52d9e0bc8c1e963b2d9c5b48cd716360e6458e4cd787560e7c5904b9599ae2e545c687f717352e563fa880d1729335e40488070fde2e42668c05306520952087c10d021e02ca666ce3d1bc205d46fb4cc7998e462c2ce9168998f167c2d1915e9983464c8b085a9230532de33585d6993b61344254c978d9e43a2649c6db21d1324615d98f4991b43a436a90f291cb14ac4724c8588a212b4ae04c81a43a10140594c7d98fa3d0c70d4c7d98fa39f40be8f9498fb06040c28dec98ef0124b394c7389661e9cae24c6582f20262630c4df022a033a5ddc05b2aad29be53782f514d521fe435887f26b12ece5d980c1177209c46374bb398c22eec2448bb29777318462d834506860ce41a39a491775318662d990f2c6632f262dc057051a546a003c83f09820aecc6b809d000e059ca9d4147907e635c0038146988301c42394c3990c60532616c04d0366069460d4be58962490a5dccbb917ca31ba60dc6f70e120c4c18c84fb0201306600291fc981f0b14606c4c12635302e14685f7049d2f965f28c96980f0c5c189805304a5301625b924298030accc7a4bff835652c25fbc091062e0c64229970697cb01245f24bf18cd212ccae04be599822f942418cbc97cb0c5c18985f72a6d2f3ea849790978f2a8c54d83a315852f0e2588bc1832652ca5dcd39719812ea64ae8959072e258217fc39705fd29c6316864714e12a3625785f508c929562ce973c919b0244cf540c1818229545d480c10db61b1c36c88cd19d6339c33491bb193a11dc64294a908fe2f02466c0c10d8e331c0608ba9151a2ee44664bbf810201fc01a4bb98cd2597c40c86ae976b19a41504ba981821b645d48cbc975b12bc2fa868a97530304175834506860b7c1709223191a11fc5d994a917a5220644082fe974b016cb664ba385660ac45e74a8d97462a345ee4ba3856603025d0c05718f92d762fb93789533018cd074a8da476030452ac6d319811c1e02287070dee0c5c1898255049a0a4c303498f808a0292466c8cd05e2251e17a8a7c919b29dc17d8a8c916b2a6454f83a315651da638386f7062e0c4c02792330ed2181c12a40c1989a22d46208b5d0181214e0478a54818303045fb4769809e6762060d6a70181050e0238299011103060a181c7018205ac2da8bb2828703040a1844b00c6214cb53847f17462efc2608315063230140b3809d107a210c424920d0156532c0e2876902ca251cd2148538286030423f82bb2d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec4764997aeea109488547dd850a1972212d7752f4504de21287330e52265ca80873d06d60cbc4528b491f6e4724a1887dd045604da3eec4250dde1ca4399832f06260daca808fb716921cf44cb8ae5084666dc3ee984d02791f76189836b0e7a54044cb84250dde1cbc3948733065e2d247db8ae5043e108cc5199b708764724a1888a50de2057461b91ed0fba1a345389aa117d266ea538ca711fae09c47ae47dd8fba0b4c1834c3786260daca8084250dde1ccc19787290e7a265c5a48fb715ca108ccdb934e95cb4724a1888a5026f04dc63e9509051661344fa815d15c92fa67d190e9236e69fc8d44b498e7a22944cb950106d63edc8e49889286208ac09b9509051661344fa92591c0a2b92212c36b084a0cc421d947f1f6e0cb4115812f043e108c07280f3132e540439e831316922fa4c5b93250f3614b4ad98cbf2d912fa6a2c8fb706624dd4a18903714e6628c93c8ce919a630dc5f487b902f26a825a4c36b084a0cc421d947f1f6e5404196821f26ea50c421180e501e6265cceb87bb18ce0c045a498a319a630dc5f4817919c52d2611d826b04a262bc5a494f898cf109421d836b066251fca80832d043e4dd41158423132e319cd528a7298cf1eec7db9aa5314633a46698c3718ce05ecd505aa584fa0c1acebc36b084a0cc421d947f1f6e08ac097842301ca03cc4cb873d316e27143db9279206f4ba4d2c4fb7851a3eda55dcac5157615ec52f4fd79a0212147334ae5acd23f9c86790451dca1bfc5724fb78cb62b341834e059f6e675c7024fb7a06e3f5c0c18fb6a06f05dc0b59036b5473f9c86781771c9565e63a08743104510962129978b53717dc32e5979acfe0dac1989a9b06920d34079997884eb6a8c1d38b29162609d45785aa395da2bfc586827584b609d2757daa31d5e4392d51c7870f0a4482d50da9f10021fa45a15a9f9696201c5a05a9d9f6e386c81b8af986fe2be2212c36b084a0a2c09f4425932e1094cb68cbe884b0dac1898425066253a4a5b4ae5838e2b92cddd0cf1c961bfc57cc2b7160529c67f3911f02f6433a4cbc627112e29c2317c6490c5e265c8e18af89693114430346378c3619a453986ae8c6718cc31b49f587f62d224efd18b1cf20adcd3d49d58b2e2b9c87049b593aa277c4fa83a5136932ee3a3988f158f2b9c65d46338c66192c57c4a9389c61df43854a738e860ff4c514a7194e22b1c1834a7194e62b1c5668a7094e72b1c5498acd14e62d82566c3f90e8a09b4c514a7395262b1c313836b062666ec5398631159966ee3a2996124352a4ea808aa915262a125a4d9bb03e92a4e14f8a928c6f2bec31b8b48958f0a2ca5b82470c760dac189842323a22b1ad4dc28b296d2d8e2ec863916c56a6607791c89c0f381c0b68e1c9c6f0ae471b526db53249b46ed817b1bd549b60b9926cb53306247935a9786621bd40675a95a58e24fad49c7e721d16a2e31d8ac6b37766ec0ae4b47968e2c9c1d38b0aa38709a4d454b9f88a658925b1c9d30c7a28525b0cb6123862d8c5cf5a9186d60c4c22994d32e556a2e137972aa533151c2a28ab684eb09d43879298a34f1ae48d3550187ee0e34a8086f10df20dac198831335154a6694c8748b51710f4cdb94e9027d338e6698be919c6319c161878b161d540610f822535160fdca8093c524a154062509500b51f5cac25093c520052b9e5739a8f167215ec5a15a8f8aea15cc59d4ae795d22b9c2b88aeab51b0394079873d2e5625ac4b389430a86437ad45c36b07ee0cc4378838cb5136a1c5218541147d6a1e5258ab90a862b0ad42da85211e1ae48425a858da61aec8875a83921e246493388e711da297c51885430b656a061b1929aa1a3434415f82c11c6d69fe3c5818d09ce2cdad3eda7d057a0b0c85e5a7d9c5e0afc7435a7b96122c3c2a08b06ae5703ccb955a5f84c6697ad3cc52925d969de290859d330569d60e3929528ad69ce8f185fd05262294012873d04a55d460e68521098216ac42588df2ea202bad38d43d0302236c4398212b4df19dcb905a6d8cce53aaa80c49b2a01550e2659542b4d7016cae35a6990a25c92d33d1df299552660209499299569963ab92190e461a2ab88d5a1030a4d025fdc4c1038e528c055801117f6212a087c065016a02140438c81021e5c42d31c04b0bfa119ad30c6d320f51d4652487510e222912d2fc25f0069173e2e780348ea32924d2f87511465697e524824713ca28e2388c7110c721d2a3e4c6a30fde0fcc3a588f90f911dce3b987dab4bb0ca466255178892545acc1c4e72c2d65669ef965d0e1656ae39a8254a41302449044cb98fa610142ca4705893a56aa151c2a31f6232e475645f386e665622f3c5e7292e1e842f9868c8bcf1a3c34885f30bce660a37fc37f1fcd14f638286ff0a793ee61bf8faa9f5343941bf8fb88de71c1437984fa96c718c45b14b618c8e18b431c8b609d6b3ea475a5a5b8ca24b0a8e2c69723896966c0a9116926b240c49a5549836257e2a80d251071a031429d9500a9831144aa494c0ab4721fc46d55558a6e568c2f081ef19d65552d2bd5492b6569560ef81e5307d694e257960eb3d3015454652a382d64a8a96bc5a5008267a2951d295107a5a12948c1c902d64a44b4251d9a9264764b3648e3a852238cbab4c858f762b0a5c2d32f190919ee29084cb0cf5) (q (ReplayFast.packedGroup 6 0x2172427c6a32bbd1fae09b8275136a24d43828bfd141201dc42783fb14e6540452188f90fd628ea4dac22b103e110a49ac0770e0a2ff45048a48904328ec47c8a490fd70fc452642ed8ade677c57342758e0a2ff4504807705c229cc09b950104ea17641768b130fd626d411584430d1a1f9441089350d064204719493596221a8c1c5867d126a1b7a4dac73d16462c4c2b38af7104215047168af91f892086595829f161d1fae03b870517fa282409b827505da0ac43f543f18fe20fc23f5c0770e0a2ff45048a348e9f41ec15a90e4874f292c52687e714910bb683d85d9146a0ad434690e484eb1c145fe8a0900ee0b8409b950104ea41ec1d3824705da2bb457f43a7964e2c5c14f8b0a85db0ad487285f7056638fa13ac70517fa282403b884f14e6540439e836b168e2c8c399833104ea08ac21398b715ee51fc17687eb169e277a13ad501048e1cf403b870517fa282459189b5109e0d345398137088609d44108af70e7a159c1b587330662090c09f88971526019403585f70bfa292c5a2854131de39bc8a19463214d09d609b84430e7a540403b870517fa282459182e11c0609d2176cb2916960e9c5864275962609d45a58afd0e9e2c3a13ac7e504ea0bb4576c2f315d90bb61d382ed15e12c4e5898b19074e2bfa701c7130e322d2a504c22514112ff6d4c8bfc8e9f0bb43a74bfd97fa380c11581b33111380e5fe81b32ac9338e1b1966297fb2ff4ae4943097fb01dc539813717fa110c112873d147e110c112822b149651fc52187eb8a82462c3fe87eb16992ff63828313109e0d3461d8a2317fa338a5a2d11322321e2c8654af7964a3e8c5a0464b8c922bda321ca330c96190c5a24ce386d60c4c427834d187604ea511c0ef03791c1642783fb2a020dac38284a514451c1642783fb2a020dac382849b1447288c0b04c51950a18fc541470586d61c14511c22514452fae2d0859d204123e65218a310aea29321f8c74911f20fc2382d501109e0fec0ae836b26ea0cc43998729019a006c95595e500ee29cc09b868b027608ac2139aa1014643a48de8ae734fa28d203bc84f07f654041b5816700ee08ac382937502751c1639e813714e60b8403b822b0886207c631816725822d24357976d19c501de0b3884f07f60b8453981372a021cf403b844317d64dd462892c10ace1c143d386af19c7338c7018e0d1c121aec6fa81831f4d382670481831f7538360b681771c1a1aec70f4e03a0f61aec7ed903b02d639026a6c49f094e1592671cd4d21c9333ec14905c997708f43854a93865e039407983132e5662bc25084a32cfa2a4a63accbb18ea41040b68fe2997743347e7816f205d31466288bea98eb061c0bd8faa98a3059c5fec0f301412fae03b956497cf1b4c86e407782ce213c1fd8a732a021cf41b5807706624aacc4486f5179a2f9c0ae81612bca006c24d80a3237a15cc8708e7b03123e4a5f3c167311250c46664bcd82ce4a64d434bb78da6404a5b3d0dd031a05ec7964b539d3a062476c4ac7a0f63d3c0c48e2c957705dc7164a5d9a7e33f40bb8d7294b741ec0c7817b1be901dea80813714e60b84427834d07f6109c03b947f02ce4dd439e8a5d1312165cb3e8a671576296c5638ad32bc64a2a569c16715566a1c0a29002958f151456383a915521ff48c54ac78a8a43a47ea87fd028a2aa255dd47f15462b0456285950a6a4a2c56183a93525299e24d859494bb059c9ba8a5d21c2295cafc87bb19822a8c1d48ac294bb15cc8de86f50e021ee452e8aa3156e297c56181450a8e0ea47ea4a5d94b615d45568ad3028a0ea47e94a5b94b6298c53385430fe2462a2b9cabb0ae6299c2b88a5c94af380c870407782ce4dd439e83130366159c39792fb00ee08f49c393250f6e1c048de8a571576338c8704a5794ae2af687490e10b46437252bcabd14ad01de0b3873d25f6159c05b872f036604bc9ba8ac700ee4c943db8a570e02338c8de8abd8ae6175e7388177200915ce2b98575157901de1b581670e7a159c3978e070e0a06cca3f8313094e126c3b7852d270e5cacb2e87b72d92175c03b8611053a587c2129aa2958f41ec05b90e11dae3f4c0e782c714a5213e1b58137087a628c3778331025e540410f822526ea08ac21f8a730e7a32ec62f86ef066230bcc47817702f62b1c5a98b6718ea31445db95f917fa0dfc66a81cf109d2d4e3a381b30ace1e9c5f58bcd057e2d4a563cbe70366333a170ca73026e540439e836b07f22b3421e98a30456087c11287470dde623c198937505be0b8481b8ac718eb2d9c5f295f92f22316463a817b184540de38286aa9fb302cc16f4151856e05427ebc3f904d6628a7dbc36b01ca6a5a660ccc719813e8e1d38b08969f1fc45a74f5d80ea61aa7aac7fb353d3c9e04b803498c7059ca184c3382ce62246664bd1847609425b3cbd118662d9c6314c33831e05dc6194be398b2063c63a4bd186a20d345f18bc902f62f42703c499094215926a6cfd91c0d33369368ccd1e4e062ccea4ccda4da333209bc097026d295e52883a514ad338e54083a51545334e54283a515511d3e12d874e98fb01746a64c67899a1984ce44c379eb638fc0c590ea97d3062c7aa4b49893a665259bca3514760e9c5254b23960e2c8c1d38b3695cb2b9455583a5150d2b961de83a914f529c67d790dc91db) (ReplayFast.packedGroup 6 0x2dfa2a2c5470a8a2dda31bc07706d65fca2a1c54316f118d65438a7b150a1c3c3c84633865201da317cab908b62b2a306c5310a5a033a131c36b00ee098c2ebc22b2fe5098e03b83d107a6159cb60804904c60fbe13f8bd084c701dc1e883d3078a0c4c5398263043e107c8ee8433317a097ec47825e84c701dc1e883d30bae159a069c31306d601dc1e983c507a2034c539826307de5fca2ebc36b01ea04ea2dbc4cb326915ce024934f010d13a6149934f23c50fbeb1d822b043e107c8ee843302c2074412f426381a629cc03b83d32c760f441e294b70456087c20f843302c20744c51825f8e821d1c2b98c3519c2098c12f43a986a24e8a1c0cfad1e790c462d09a7085c34044803816f02f2386a140cbcd351109ae135817902ea37c2135ce8302e23e6a131c26304d6051452187fd149509ae55587fd1545098e52f87fd14c9097e5248aa9028a298a079cde92e3e39ba069c0d301e62f42122c4af08d10746533958f0b2903ce1b580f3009204f209bc18b2be252ac07040d384fe01dc03fc36b065204f203bc13706d601dc1a4843d0456087c112807f01a6074413f813c83a31cf42b3825f04c6034407980e503a209145e68f27093249040168e6f351e05dcd464245812e697cb3e89a5132626dc4d689a71c06150408484e883a30a0444b40d380ee01fc12f826306d604dc1a4843d044a087c115843f06a2540439e92ab1026207413f8281048a039406980973522697c1768b9f05c1034e1a4843d043e08949ba822b04d602062298451173e696203fc36b026e01dc1a4843d044a087c115843f2a021cf4189807f01024aac409823b01e603949ba80d320f607441c08573062259f403a826a87033f1c0bd8177216606cc71741d1a0f64dd453392412e92296c55d863281a70d2421e821f044a4dd411d843f103a204c3f2822b04020d4406981d104d6534c13786b106224c0c9ba83812bf2196c5b291b522e90e062eb90e0862315bccef857284d725ac01a808f131225fc6a689450aea295a0e8c95705e62532069c34906a209ac39082672cfa259c4bc894d12d215ccd418ce2810301fc1b5813700ee0d2421e8225043e08aca80873d0ace0204394898b06624dd40e880d307022f34188438184760d241a8826b0e422a4a188c31107523f540a28a5305e6293a188ca6d05e62a2a069c36b026e01dc1a4843d04760894115873d0ace0d44a80907b01a60ea45498fd704de1ac45e68aad15161a8c85b41d186d604dc03b8349087a540410f822504561cf42b3807f15560744d43831083a30dac03b80810e520cc411d81d114e90c46319814514c9074607280f300ee0d444be897b006a0bcc7eb8a9481030dac09b8077069210f4112822b0e7a159ca80808103a22aaca808aa900fe5404536836b026e01dc1a4843d04565404551813706d601dc1a4843f087a08042a387190fca338c4878911123223cc46e88e70b6e429c1b5813700ee0d2421f87e504b2540432386d305e61b1c3c68a8b0dd22b343068aa683a302041b5813700ee0d2421e807f087e1f9410f81d10a8e1c641d4876504ea249c4908913111e0ccc188813706d601dc1a4843d043e298a199c3ef07010c4667196630666270c0a28a4e83a30dac09b8077069210f41158ac306d604dc03b8349087a087c532807f01020c441f7814514ea540409b836b00ee0d2421e821f044a08ac39e856703a24dd456941d1aa0204dc1b58077069210f410f822504561cf42b385430c66080421f825906621c3439981d1186648ec5db8ff683a3150c3f2815d02c2006c011849b0166028c5658acf0c824a7c39c862f06c6243c41c81d116a6374a319cfc526ea05740b08ac70036126c05140818e7a2ae41b5813700ee0d2421e822504561cf42b38ab700fe0dac09b8077069210fc3f2843d044a087ca80873d0a8a02045ad8b8b07de05141d4876513863f54449937512560cc43868274810301fc2a2836b026e01dc1a4843f0fca10f410f95010e7a1c3c04083630c66190431a86371f1209d231bc73d06d627bc4f68b8717121ccc8e183308c671f942a2870f250a244446e8aa104eb0ea43c8408196a22d7c1f7814507521d945bd879080ff0dac09b8077069210f4112873d147e0dac09b8077069210f4112822b0e7a09d43bf8567010201fc21f87e5040254047018a43149215043a489111232237447385b714761d943c686d3214d18be3a485b3915216ca13ac08100fe04dc03b950104e90b864cf89a5137626b44d9871307e109d61b58349087a087c21f822504561cf45258813148624d4410408186d604dc03b8349087e10f411283512a021cf4394898b103a0cc411d80f3025e225c0408275352219642fb85fd0142596cc978d5f21a228d213ac34900421c8492f408184760d44137893f152501fe313889700fe0dac09b8077069210f4112864280ff0dac09b8077069210f411287330662025c317407784ea189c44b80770e0a3edc5fe8a0904ea04dc1708627248a020403f8247047e18cc31f89b3136200d2319c9af12e200d2170c2750e0a2ff4504807705c21cf41b586370e6618cc1984637ac3e09d2319c0f30c4e29cc123863324fe173430f8637250e1abc24e84628fd72cd43898b3e84eb0dac13a872f11f21fac3828bfd141201dc39e8935947e1c4c52448f9903a))) (q (ReplayFast.packedGroup 6 0xcc2565c19f27fd2b26af192f2958f0d2419d829c8b1b1634b5946eb87f607f2285d2f524ce1f14375850a9577139c224854b11a2235441788ad0cbe510c48648b9a60a22e4add854c957314dc0af4aab808a50c4399c28b0dd247d4045824d0e660cb2554c299272a0a1a37dc66109820aec16791d5000a000437d953c95430aec3424a93825e50ba046c08d21ba2a4c871408da1ba2a2c6b8808d3486435a046ca8b011a35c2549ca93154211f486b4aa78d964392003c0c5000d2a86545990f1ae12a560259556951712148658a8b246638ea545ca8b0912438a545ca8b090a65448654a8b890a432c62f8c5d21be11fc24490d721c62a5441e8849151643945508ed70982016c05682c50d72439c552c25f23752a2e5528a8b1eae121486590df08fe435c24490e3152a20f44249a1533d613948738a55289a4384b548ed6954b437c5458f570316025403c9031038604e4a5e4a8b890a432c23f90d70912438c5458c5f18ba67a487286b921ce637c64b4aa1a44665da54ac0392be23d5ccf498d721c92a2e23f90d7090a432c545907a95271b6483d4a8b8da61b1c36c90e521ce67ac871408d88ee432c23e90e300962a2cd39808c951711dc865847d21c652a4d3090e494eb073cb3685292ecd29ce977966c87670ecc2a64a6dacda073c29480bd1872212a532c4df08e929860638a6094c7143423a4a6180a606d419484ef0201296e17d8a3c94a71294a61950c83f332040fc4a5180ea186c2394a4f8e5a136427f4a23aca604ea09bc11f026d28269a7824f14464f1a2ebc5d9049a047c18d85d693df10c441249ed8aba155c2b092e08aa713cc2a9424585663064b5f40a1895e015412294fd0141277e3ce870a93870dd44e549c18cd2170c98e85c8936f0b64c00828d277e02dc1858017004a65524dad21d00da0c1c79299b691db28cc17e8a3c901f203cae148c98e2623b4464874c93670dcc3ac49af87fa4dc249bc44112720fdc0b0471b880a60ea18ec71b075e0c72467c7272e651d8e1eb928a87eb15ec1fa88ed0ec6233c49b49ad90260f4c21f48bb8e5222ea26ac1550415046e08d964a824f0f4c40e843e81ab041c26a80d50a164a0409342798e3e56d413c438f879e0e3a4d3c77325621a424d2c005013d267e14c93d0836f06dc3d996e0932703ec07f8329037d0a1e143806900ce4d22143c085010e0a1c8ee498988764d0a4bfc719111e31ba49ac5d90cfd1c6638c88cc9257199c26288c2924f0d141a18339068e2f240b78be0924306140b58c30920b141cd3548f98cc213344614769851a093a38ccca10ed21c6246ec05b29d51c6638c8c4c8ed31da462648cd97723282454d6a71899224e5eb88531911223e62687918f22316c65e4839862a0c6429b9694906314842ce94389043477c5dd479199421b2c5dc478dad2e026a3b2cbb919111ce62dd81e325f51c66060827117b91c3602498468e0b1e2c97f46fba3ae590231bcbcf119a31aa2a2c1ab27fd0f461638bf284bf27ac00b9417093a19c4231846509ae4e82050c5ff298101fe5608ac30fce2b1203bc07700fe1514050807707a20f141e9836b0c6e087c20f8433048e092c12f46958496091c043425f8626021cc26806927260574539825e8c9319143248afa8d07409c5f590248cff0104418845c8c8319047aa8b3e8c83201c4008b4a8c6b2d2415046338fce2a22317c3fd0831175e021890d09ce64e20b4c3331c2258f46f14145920a05147008deb02d2385a2a3c775240d098e6fc8e4902ea378a050c0a12d8201dc05080f50e6a098c1b5831307de04ec20f91dd0a871bec27f43ef80920fba274c16f341d0a0614089c11e710a060b781811e510836d2c98152c7d0286319836b014204ea0a2c145252637720a2c18102de376a050c07707a20f4c11582810141034e0ba8df4814301dc21780d3041a098c0509611056a38b2050c077043e083413183d1078a02842748e4908ce118400d849b14f628d45288163028a3802274d8ad150502869ff80a081a7083413180d300ee559411584e881430284985801b0936058c2eb44e987a20f4cb0882811cfd108602280a086670ccc7b2817d20810cce0c2818b1e7109d6cc8998c826f00fc09b420d86d609d4115813f00ee0f4c1e8820d0a8609d4115842101a65b0c199863309d2151c5258a45149259a4341863f2255151e0c2818b1e6a0b047a24543950e28d42a38a7e866708ac131807708621722106c2750456108403b83d1078a0f4c1ca820d06661904522433380ee0e541e983c50842083433f8275045601dc13180d307a218bc1999668841b31445428a83150e1fec1068a8484eb108403b83d1078a0f4c1ca82750a8631445428a83150e2a043fe820d841a18d213ac07707a20f4c1408274841b083434a46e9851615ca13ac26301a609d415d862f914a448213ac42104c6034c03b83d107a6599cb34862f04ea087c320c2bb0667098c069807720da05f41948f9684eb0f441e2839504ea1a0c19993752bca3e5c8d0817d20da45bc21784330b460acc85c4333812a0ca4320427595922a9453087fd0e1e1d94199963504e919067cb92d12025175e5418a7b146a29fc528845b028a3f8a210c7290e8201dc1b58313112e21742198421027604fcc51828729d1151603b836b0bad150ed3d85450a86) (q (ReplayFast.packedGroup 6 0x30d2318c7430ed64c6218ec35706390d4e175897f0946126434784a3093238bc71d87f30d2226ec1a984552d921f9c31849bb88a231fc35e8c828c6338ec3188033003e4a0c37fd2b7049918c625184991c5e38ec3f986910ee2114c22b861d06a61284228803113ba28044e98631144227dc403862d1422433c89683a5073e1bfc34f89bb13d205944f38405287518c63f7863113e60c0414f89e293a7285c3f78a1a8c6311443f7869d13a618c489649f5a25a0b3c77247f39c761fcc251849934c91fce2298e3b06a60bac4bf84a32c5e3e043f987e719791fce24c94408fcf128c24c8457005a4d2c305c76b25410d4e71d8e2f094611445038c7f06a658bc641435388a2114c63487430e820d4c3a284a10062182c50b8a1b0fce1fcc3e18a1913fa31e421783c907aa4a9402e89f4940f0bac4bf8ad293c30dfc7f049dd93c21fbc4ee4a0194021fdc4048a209403281c3f78a009f0f1fdc4c04f819c5e25e43fd897c9ecb0734a624f598cee5b3a797c2b31e5d3d5e26385e49eab218c43c99dc9e9f0dfcc614f45a58625d279cc73112cd3cde078974e9e6b625ca66820728513cbea3891e09e4f018ca4c4e9d8c5a18c44e94e9b84ca189273dc9750d3a2602738c499003e02922aec55d01e213f24e8c9d10c8e2852724c39721d1388e3a2834d06a21d0c7114e3d8da64672569c4a309322b4a5cfc363173d38ee2518499286d38be8b4845108a6273488e4e2dac425fb48974e17a222450423c917c9c1f1cac303473b801e002c8ed88490e752b66c148ad89c1b2124704c2cf2c85380e6fe8de702ea398a700c0930a625e726fac195201d37ae0ca8de983b657926f1cd4d299137862618063039a02aca6c92fc9bbb03f4c4f80f89bb7014c19481a7247d374e2fb8e729abf1f5caae473b838e1cea6a6c319019a5b22671c33d066233120eac1d5300d33861598f4a97c31b6436a90b096172c2c9648f6496a72f845a98183030e05fc6f54cbd96be49fc3554cbb9cce45b47bf94af221532b6aff890c992f20744d94c6fb1f2441262fc5352d91317602486030bee1096bba84252209316e84782c71dd130e653482f314ed30d636b908698670acc96e4baf977231ac6568487175d30c61a486211419188e23884dd29bd173e22b85ce8ba3188431185d1185f1f643574c2385ae4c7260cc4cb0a42503a5feda67130d230e22488c2927324c449c482786ea209a069cb0b01a638b25f5c56128692f8679b8b531bba063470b4bdd8ee21ef25ebc2bb1f012f36bff802f30712f261478049011647d45dbc36b04992d4e5db8f5916a638f25dbcf371c1d2e7ec24827a9237024c033984a90bf14dc9c8485b85764d7cc6b47b1a1563c2ca848da68e9b42b478695091b511c561b883f90e360d5408885988dcf1c3c3fe874c8a1304643d8438fa90e16021b2c3752ca62efc09e431f82aa10041c741258c722f7a083c3650fe2041c092885b10be499c48d85090dce1d320fdc7150fe207ec18f4b8ba9a611d25c4c72713652bee014801901f103ce079817115f52e1ea7980b896ff3f847f884771fe92deec778ee0825304a403b4b778e8a09b41aa4b5f8d5609b43574b5b895e180c3474b538302061c6f04b4f8ba6188422b80348d33148426085ab2ea215b434d8699168b02bcb898580960319a435546e58962546a2f2c2c1058e597c332800500020aa48eb96cc8bc7178c37285e487470e8c5804b298cd212ccb179319270e482257bcaf724112c4e0c1808c91df1ea419496d4904f098438d46358f660a8452986348d2b1e743d794590c0613c465d8cd087bb16fc4164171962605c41ee8d3c8bd316fc74d4567968a526a1eed9e7165205f40b88fb1161606245a78fe1031202340b88c2f165205f40b88fb105d625fc1ee81891616059c5a985670bd205c434a90088bd3012c25685e90ab6118a34ac6cf0d9640722b3c7ab01190f760b3818902e205f47d88b0b16520bac4bf8b4f2a122d7c5ad85bf1e6208cc09a8b771f9e308c2b3849b07ba5adc9c991dd2f8a1a541f743dd84665424c2196553286100420483dd112e209a2b3c567188a15a4b2a852d080223bc1ee4b778b7e08cc2b38f312a1212b42798c4530865954ca1840926b12d6e0b88b5b20192d7e217808c96b706240b8817d1f622c2c5948b530d9e40225a7cb4f16a766cc7e94b4f84e240225a3c6d920312ca65a38b2902e22d3a5a8c4ad2c1e13b427993a700d6012c253852f08de5054ab6870a969f1b4c8044b4ba4324cc4b3c45f988664d0a2f4c4ad00964e9c23185e90bf213b49c3879f0ad12d16b269590965305c40c48fd302ce05c45858b451fc230bc3d98675177212cc594856b2b160a825a3c1711f852d167e18b45168d24d62728934968f120c8034b45968a1b1c8054b45abae11dc7f84b139626679a595c4ed270e5fba237c7470e8a11ba594d51f2c752c9e13890e49647132c0564b19ad6a477c9014b1396162c4c0b8848932a2401a58bc4ad0a5a14bc9d0846109e62c5a589c17116252c5e2529481270d2c4e2428fe096231864c314b0da70e13b499795d4961705c40c5900295f73e1c0bc8f2e95f30cfc19d81fc8d0f1a1c34484aa879b015425684f507992bde29684a732992b4e569869095e30b144854aed8f2a1e8498c4ad38f3a1ebc98c4acd8e5e) (ReplayFast.packedGroup 6 0x1d14b17927d07d10fc625080310ee21e5c0b192c086a70bac10183530e321574396863107e1157608489668a8311ec6cc436384060424228845512ce1cb42b084fa8603080c71789e5103a25e2132c45708a6099430e41098602080c22b8033003e1154013803106c638bc2a087430ed604244b5855d100e1c2c39189788213080c2a091d31292491c4b4810907fa0d8cae1856f0ed61d0c180827308ae11542ae870b0e561c8c4e89a8112f115761a9871905f2254a2a0c36307e338bc10189810fde2f6c4bc43638602080c019801f004e00c4409881f103a26044b589790c8e0d8c389831d0f920fc44ab895f07f262e21f4ce7b19bd0c762a0831c86031394101894d06023e9c1f489810aba080c0198031003e009c40f896b1f4e39ec26991668abb080c71783530fde25e493d865314350c064a684e50406128c2288033003e009c018830104ca1aac3278a1b06a6207c4b584d322090c064f4830106de080c2518457004e114c40995c306a61114aca92b90d5a4b0c3278a1a8603080c251845708a60c0435786ad10264b0c3278a208ab30d0c21e433588f60cd22a0c56f0ae240344b4433588ee358a18ec57512910996251801f005a009c018845316be2d3c35542039fa6080c4be868112a5080e4be8a070fca115c229820304ca091c4bc895312b60ee45ef86270c5a3d12101c97d140e080c251849908ae114c34585590a820cd418e8ad3238e20921afc7410e86209218eca070fca115c22a893d12c625cc4ba835f0e2e46fc47888c111d620dc4888929063a1c444ad89790e521d0438589530ec23b2a19ac4a309321a2c10182611fb6114419a82e72f22423489886c722190cd6101897d04c2115c2298973066a1574310454189461264345855904063f6c2a083f90af50cd638b8697140e128c019801f004e00c43558975102e206431491bf12f225ac2e588c1066a2444373457b84c2128c0138fd9267a58bc41345418a8215761498fc48a83009c25184990d16156410185410e82209c05982611fb60b7c3f382e28a83128c24c868b0ab225f4503820304c23f6c01388250e86101c4138fd887171fcc314862d142909762bd8a568407128c10186af07d225f44c0895712ea1fa41c5893311ee244c12e897304ca25e4316952f048e256a132c6530e49080e4be8a070406206440b826488370b241678ec484cb281c3f28743004e00cc00f803112ae25ac4bc870f04ca0fa420d89750ade1f3434f862d0e92243c48c88f311ce09744b984d3140e1f9422b8455196616c438585411e7109963878a070fca128c22b84530d2e1ab413286210c4e193c3a48973122e134c33e89030db9106ea2a895f053e254a1f4c45708a63a6a101c97d140e3f6c2518033003e009c018896312ae0bd420d820307d22b4c40a86ad12ea25ac34f90a50b4a42fa1f4c95705ea0fa450387e50946115c22989790e1e0d842ae86ad04ca1884313864f0e9658dc7ea455d86c21c3c50387e528aa257c1ce878f082e25cc450974b122625d4316874a84073f6c228896305ea311c503874308ae007c22a80270ade1f3c3e6870b202620542c5858712f225244b48fc506c2080c084808512861574322929b12cd106e7ed845112ae258c17a8c4712fa281c3a1845708aa106c3e787cd0e16404c2de9022a027258c17a8a071fb6128424c8033003e009c018882d12d62b4c39389750ac6259c34f8541216d106e4ab896305ea0fa450380271fb6128c25084990066007c0189013083620b44b58ad30d5a25d4a2a869f12be429485f839d0b3a41ec2f490b68837281c3f2881512f21c3c1b0841aa0273f6c8115011867e0d3c14e45158942115422985150a3204642ca500d88aa114c08c851c841f00cc00f80270062258c4b5820f12791c96251849908ae114439286910c0d3f6e7e9808181020a647e24fd58c4e281c3f2845708a625cc32a867d0c4a1a5c36f408181020a2c7e9cfd31f8b1144229965b1f893f4e00f8027010d1bae08686ea9f8f1d4c3854fc5b25e35f2738d76f329138de0bd8e7094030d1c71b49ad8e4a280239dc16b0e75249e158989c8bd306bc2f449219242249a1b6c3fd1359049e1b681269257112c49545478e86151a7ddd5091ae13ede2f594809f5b17f49574c2d86f24982085c10b1f6d2f965f28c2c9f570b6cc004c978e46325a2c6c4dd0b193e9e1fe9264988f1c6462349c7a6de271a7d1d9072a313e6e15c995e9f2700fcbf84f89899261427c0c52d2f0539c643b925a9c7701bc9944e37867e64a265ec2bb329531e624e952898d712ccd0248e58b72239262dc1772da508461008210986b1d04c2c4c31894a5f5a5c9c1872fc52d8e15b96e696175a9c9dc4ad388ae114cd2d4a2186a6286e4b9845b12cd285e0e78fb0940f281c50b4a19890a363250bc9790ff638ba509c3f706ce0f1421f4a1188a2115427d4a07a8fe1bfe019801f0dfe09521a9c35308a239c45c989529403115c22886070ca65e2a4fec7b70e561f724f9c3d3242527a625189e787f265ca4f1d6f3057638da4e8cb6313a1098e585826284f743741bf8fde84ef09ec19a82769137471c32a45e39136178a4eecc5b059e0b2476043539c760d4a4e9cbb918d50d4e1a98451222d26ee19e92368fe7285c31c8a128fcf128c22b845318610d4e717835308a2)))) (q (q (ReplayFast.packedGroup 6 0x5423b0c6c720451d3e2fb96b126ba1d2ead995388e930a2ca8485f728020c1c1f791ee8e8b1b9c70a4741a5824e0a394c5c90b251c96162931c8e2f0a2c504471390fe230a0a9c2c702a51b9e919871282a70dfc29481cf294a212c43188790dce054a389c6ff209d1c3e273854a8dff11dc81f46e7801e0a9a371d42327d91b769c095f28d3f14842ce854c8d3b1244c1946998d7e40a2340c5711aa1138627096c88aa7007c8fd84ad0122119423185f113da154c59546538cce149c1bf864f90fe24aa322c7972a7213b4017932f0e164e849d846318e8a648a052d3bf002e656c052849d2c5d18b6334973b2c5e183c2b2417382e629b2314d4e30b3118862fe89b68c3b5a74cd84607aa162e1a2a0cc0b2d620a342a082d9344516ce16c89b48b63067ca18457b8a5650aa2bac6d320c515c623f904e8acb007c334809109662bdca3b45618f2a51aa2aed50918fa356a2acc12b00ed15063348c0b05b20a3435783050ed66614409928a8a770944127823d0e6a1c2a28acd7d0947542477044a1839e132c0bc94c489332a2c6b844578cd652143794455812614ecab444538e624d5a228c527203d105e27296c287e305b47cd43359fea3de477d916129263982070c335212212146b040db81c2000c06d43bb80c6131ca518003298d0ede25994bf0f66600a137c3bb076e2a1a134c01f04d209bc01a43e996ca486cb0f43e7803e4dc4d278418879305ac1d6d46124150e2e219882c86bb060c161809c86a706147b2431f839a1a6218ec35d0f1d0c3e831918f039a3c32180c647173d098613086ac84cb0cfc9a2420fa0c6048c7c6420386820d3421f41fb83f611dc2428d8e83f7150489c4107a1ba120c0834127b3b6595a092c2bd1ca904263339536820f437423b90da8103020423d84771b3902066c88485227900ce1cf830e805b11dc8494027a0c216948b1401f803e38bc016820312c6009c40489790e4618c419c971c804f007c717802d1f0e258a00fc01f005a080c251845708aa1f9440d8811024e009c30486ab00660d8408383130e5e020409289811cf60fb40848417041e1c2c3b881fa841f3154a008ce4824b182474e82470715042644e92f51142244c09383ed00660d8401387e50e961b8c34e87c4820f007c10188111302049c180895b024e0fb40198361004e1f94316810916ad00ce00f8203103625e2013c01f0406206c013897880631cbc38540278062009c4ba8033020e049c00f8203102226044ad894d07da3a8c084c3ab12a5041e01981270fca193c4ad897312a60eac09240818602049a019c01f0406204409387450e5e115c22a83130e161dc41a987610fca114c019890f25ea260442787c5238a255a019c2030e8a1cbc22b845506261c2c3cb812706c21f94228874b0e2648bc4b34027803e080c40880268063007c10188110c4e009e1328974803f00b44b18081040600cc00f8027006225ac0848e2f0f4e0204101831d0ac2259c22b84551c5e1e8c3cb820f12b60d5c083839712be0c5418f926b0e1625244c087470e8225a44648978820f080c04087970f461eac2288106863b020410184a1093211444a185650e5a0c7471787ab0f2e1e9c107895b075a041e0838c5721ca2f9c38c420f840602043cb87a30f5600b422b845506261c2c1a08acd0792083c1f38561046e310a1f3ce070352310a1e4c4a10932572495a425d8ed61c8ca274081805a0974040830c86c7076c666425d805a258c016831d1c5e641c101845708a211541808c470f322bb41b1872f17ba09721d0c37f1f810d8e180802d063a38bcc83820308a2311c5768033003e0d8c4d6825486c70c040168e2f040611446238033003e20ac318872b04a90d4e1f683e713ed0c76084896e86030bec4a9425da0f607ee4a9839912bd049e0168962821300b44068962820f00cc018801f004e25ac10184a108ae1154318870b130249f418e90e0805b0d4c08482030066007c013803112ce07ec10083c9005a1cf4955836706da24f4068898104ba049c21f8979103e25ac18e81070a2a25a212ec353040600b41b3836d13024aac1e4810912ce1cf40fd83631286126400f80a309421154229834b07f6548cc49822f129214742ad825d12d100b61e482030212259c396836312860d4c24c801f0946115c019802d004e00c44ad8a110ab625ac18083e9069a0d0c1fb934b12be0e843a78952860300cc018801f004e080c08489670e5a07ec508855b12d614fc4ad82010fca204c4c0831d0b660c021f4c3c9040604244b3872d06a638bc21f833906e618c44bc87f113010f260fd82030212259c396801f08ae1144019839507a610cc4ad8a110f661bfc12a89790c0e189c18741fb840604244b3872d06c6250c1a98499003e028c22b845108aa0fa41e481fb07e211141a6870b0f3e48ba1f8c3d306de5e2a0fdc2030212259c39683631286126400f80a306a60fa41e4863113020f4c4ad839508a200cc22a80270062207c40e87ab12d625e4281835b01a207ea1e4c3630062128410183c902c60d4c24c801f01460ce41a184450f56248461e43e988ae115422183f107d21c2c19c855887d30d041a6843c86a7126400f83630146042410184a30942115c0198455004e00c417583531026207c21d843112fe259c4b5898112861cb418e83f10e16) (q (ReplayFast.packedGroup 6 0x407668295091bb140666d59013aa123c3a806c6bf215d3f6e91395869faf19a463982a121d13f560e28fd38a4e4bb27e2c051343119162df84ad032e14c4ad885690bd219127d9d1dd24e13e9e02889ac9f4b061441e88432d9e4834d374f9b8efe20c220bc1850f1626ac20b8cdc9f0f5cdc3564f65895a531c04d883d232a32fc6d390071092012c049997b08c64634879990c9eb327147d04f4585d63cfe03c874c9e731b3c8cc4aa985d625fc14c804b32da2aa2765c2d90c6223d2762c0511ce914662bd92f7035266fc0ef85189d7711fc6b24ea38f2a2092122c83f10f2091274ec73509fd26b64d68e749d37014473b4027804e4632747c1c908a139ee40182169c5f01447394e2586fa57ca703c60927e616626e3c18f262536662ce8521007e062caf894391eb220f26b0d4132639337eb5593a08f47018c42488b3015a1e8c43e44178bb2105a63ec49b0a664e849d34c5780a233ea623c4bb0bc901462bf805097874aa400d84b52c12295e298942080a3014452b4ac9832650c2028cc47159250c4027809508d611f439996dd00a12b265e1846b159248ec9bd4ac997862b22623cd9717872f0c6234c5588fa0142623d2e72476310e23e9194987b03340b24bc3812a11ac61e8bc30d9601425e1d2e70976112c2a28bc308fa438cc199006987b4b9cafb4bfb9f4a582c6994bf19afe4f6c6c34be7838a67725eec52b24fa43ca5dfc6d923492e7e36590ac96af1b2c35f90c6965716ac0034af7838e0dfc0b698c295e31e9ccbc856695db6254aac4ad38cea5e443698ec68537527414d936e953314d42554a1da1a660cc7f549639fd6566c894465382f6194a49ec6c71c55014649e8051143a258c3f98e728e871d0c06298f1257649acbc784d932dd2886204955c943b24f40289a2c94370a342fe865892c724f4028869388ee391a028c007009e288452b869300c62fec4b180512862287491984771fce1084399405194ae001c510869300c62fec2d58a1b041a014454c8acb08fe35d254cc47f1a85286e9738d9692c7295c0038a210d26018c5fd8a990da63f2450d84b119d6258c83d4ac98da6274254cc6d325ce274623b90868d2703043498a992a1248cc4e88a1dab6e1274145804f143a0c34b1791e3004a019c7eb824c953348cc10680a508fe11dc688469394421a4c258847f25ce263c3698d688d27288406084771b2e2a6463f86931dc92a6614993350da63b0252bd233144711dc8894a219442288c9cb91949447288491d84772255288697396bd12f92876149830693ef14d433884aa93a311dc772493d927a28244fb92330d72274250dc477211527de97386b9136f11dc88d493d936e24f44f4d3971ce924f64db89e9127a11dc72549e988ee393249ec93d136e27a240ac9b907de20524f4cdd313d21b1c4fb828d336250041838053140f0fe45e882e893ef11dc71249e988ee393a4dbd233136d274623b912c936f48ec4bec477223124f649e8a09127a26dc22c847f12fa01744fb805d140e52a467d497d9d1e25f468249b793d224f649e923308fe1ae44e886752f2226da49ed23308fe48ec49e9118942b48ec8984a118d724622504c6b91ced281e3638e3293ef1b1c71849e988ee393c02e89e58d8e38924e8d50908ee36124dbc6d3211d26d63638d64935b246c67d4981aa1238aa4bece8b2952393a4adc95b1b0525e64318879318525d63349466927b2f3c49e979092e716948c847458e8a42c4209907a92df3b84a548f0a92d312d4047884e92cf53bc7f549638b56014633282b900a1257e4af849b2e05257e0cc80c52a72292a210c19f0841256e7739509211901463c5805109625a6c23284e50bb2371c4d5495785b218c24a9c78b25d525360f68d7e929313944d54943ac6249f249ec05d1b8124ce00d938e92572ae43e481c2925321fc373491b9c8e52a4739480da22652a48c24745881e435237fd11f1ed23b9454c8fe68dcf58bc90384aa8d2701140874681830e05bc69a461da69e56fa003c007209d15d6025828b0ae9001e00386ff20c21874a5d86cb20c5187683086bf20c915d625694590c0613b4ac586930f3614ea2aec79d2b89001e2ba855d0dfe1a0414c996d295254243a285fd32a24e9cb61865d093a13943939063000e3aec25d905d1e7e295401f82bb0cca417c36791d5058a1872003d3b3018213c43858ebb0976001c42586cf23ca2bc4833461da63a419a2b8c299009617f4128455d8dfe18742ba85710aba1d144068ebb0df6419230ec5750ae215743738cf11a16356c30e86fb1ab118762ba861d0dfd1a5634a86928f47071416293f48aeb408c3d186810dfe52a42ba401f803e246a343c01f0d0d0d9600f83649243007c5644919803e509a08dc01f0235245e00f8a229227007c5df490f803e5552481c01f2e5523de00f920891e7007c5f848f1803e6532473c01f29f1232600f8fb29183007cb7f48a1803e522244ec01f143921fe00f95e2909f007cae04267803e099a41bc01f2aa1209e00f91fe9033007ca064817803e4732255c01f095500d600f8034902b08f4b9a480da952418a3f9c01f009617f414991e32eb25b0c8fa802129ce03d41b58a228fe31f5c3be41478f9e170a003c147000e3ec23f3d1f52db11f2629b99b515711f1683590708f471b64830478f858a) (ReplayFast.packedGroup 6 0x17f4b6184e5052609d41729755177e478cbac884129ce047c42b831b01b52efe4be8f4c96ff25f4c1782748f631b2c3d847a3894a1e8a30ecf6523090cce23b9087066609d462382e48667187413a82e508d60ccc4be8c4d1e923b04624817d000e631cd424ad382fa3d8a4bec6d304e9187623b908705ca518c13a86d3210e0cce569827592fa09d440a828b16fe11b42fe861c84eb25f45bf881532a20ccc13a82e51e8a461c7c6952d2be12dfe1998275168f1afc8ca497d866625f240ac33304ea11f636390ac86670ccc14582750d2e11ac23e85f7102911f69cb847c927b447c0c790ce866724f4199496f8d7e3da2199c4770666421a49ed4a904ea159635f86c721550cce363827597720b942358565066611dc49e8b4704ea44641458cdb09ea001c82e818321c909d623b828b177211ac4b7892b0402061481c827519aa31525a3c2e50aca2ee4199893d051611ac5a3800716fe0624bb290e496ff2ee42b283331f192d1e5dc856506660b9449e817d1f1925be74d9120927b15945dc8333233625bc2b28bb9066624f4ca88c4292df2ee42b2833308d625bc5a3800719860a2c9ca8cd8968f25bc49e856517720ccc14582eb00f20b9462185fd276611b49d395992d86439424e874d230e13949f582b700c6547404e918f107a1f5442489b7ab5a1aba4b7c93d0aca2ee4199846b12de001c5548c4292df24f45dc856506660a2c175807905ca12ec100896f0bfa4e9c32e96c30936335c272874d1f1a461c031951d007e463ca6281c529c925be2b28bb90666310a49ec56517720ccc4be46ff85160c0c20587c9042e047c499433385160ccc02494bb08d652a4914957f0c06225c5b0919686670a2c172846b0dfe0ccc49e9987000e060c23b87e721a524f637f833305ca11ac23b8c831eda24f40be80069257661c003480d830a05f47cc433385160b94028846b0cd20cccbb182a1101a661c00390250306381436a8fd6901b19a4150976305ca11ac4068007030605f47eb86d51eb50cce0b3828b05ca3e9c199847d330a1d3c9b9433385ca3e9c23b83328fcf0a2c3f346ff936e1bfcbb1847d88ee11f2406c28b00922c2c0438341294d1bfe145846b1f4e001c4b784770dfe11f431385f718165ac4cc295b326ba4d3c406828b00920b9423583bb16fe0224077953888fb11f488b46ff85ca25bc23b846b1f4e001ca84828b0dfe302cb5892ab060a0b148f293cf10951bfe23b86ff08fa447a37fc2e508ee018c235800700a212ec23e8f6918fe1bfc01f95f117fa531441e9125038a21248f282c5060a557449587d51a9a4d724b7d509168e189c23b896e968f11dc23e8ee48acb15949cb90ad236a43442b2939705ca11ac5df99511f2e2d1c87281770306001c9259008968f13d4ca882e508d60f34c0f812f000e05ac5a34f9780c60b9425d86d9238a3e7a5dfd1b50aca4e5c02482e51f2e470c19491bb177d470e872818f230d2efe5df82e508d606140bc8007025e5fdc5a34f97a36a43440318565272e0b9425d91c31f2e471601f96cd23be5afa8e1c2e503163e328dac565272e46d485651bb8bfa4dda8dbd4e7010d46d6172946321a315949cb90ad21a2159486ad397233543462b2939721aa43428d0c3292317539c8f150d58bfa0a4cacc8bb90092043c78650d18aca4e5cc1650cd95c24facbc750c78daa42aa85fd2b30316649234ad45909f213c4a4b84af0c061a525bdc185030643ba4eec6d9232d26b60d38cd1065204bcc3c456588ee446423b8b7b135a2ee4843856500c6029c2fb829305ca12ec85c89dd0566518cb66884b107e21e404d956f000a3db415396f106fa434ca8281771fd542e62fb84b3052619a44ba868b353651fc9668c768acb15948478c4928f63b022b2d11b052617dc9d989752b32159436d8eea8a3304bc28c508d8db6467a5bdc46b16f64dea74dc18f030a062c0bc90e5000e3dac74d8fe896f711dc84389ad08ee2dec31390b3101a0b9484690ca96f711acc658b7aa1670a4cd4d85f716ba5a94a3f508d831e518a840c18b28c53a6e09797f6935b26b423b9116935b11dc36c908685cb0b9435c89ac9ba712ccbad469389ee5432172ce9b05ca01446e9869332a239ca349c0510d2541c616c8fab051a0c0c214841d0c62181a836ca612f1e2b84c0e505f8a6212b402b81a332a649640b085f1005e03341c39958a0bb5b640da83290039413e67f986919dd3b1602b85529ba71b2c6e98ec4a0831f942e350378a5615ec2dc87ab0e8e4b826e9c2e500a212cc23e8dd32881409e01580970499409633484b31c5f024c29884aa98ab5bc4bc78ae129d90b96172846b0402315262bd3eb08c50b9623f8e2f05ca11ac003805108ee391c8128aa918ad26b623b89ac9f4f19a4b178b0a935b014423f847d135925d62598974925358ec3d089289c5f0144349847f00a238ac3698e2f0c4e11647d34e2f80a238ac36c8e2e9f8b149cc4642e585ca3a6a2b8d1f7004a15c2172c2e51f89409623e8e72a03f13b4a2c42e585ca3a6a49ec0490516645c043491b977a523a172d01f08fe24f4028862708d611dc48d82e4927b17dc33a8bb908d612bc02b9459127a302c146943717a25664336866b0c4a4fac32b947f2d4a22ea80fc05134712d3e00d9674927b014449e4a998cda2a62134c269169d))) (q (ReplayFast.packedGroup 6 0x5948b0849b28ba5c825d6c4af175a51646ccc87f27d5365e0c49462990f01448af8bbd80a2426c5de8c8716fe365c840805128663d826cbc0512136321c7978bbd80a22ef477d8b7f00a202443348a4f220933a60289104977b57a45bf8051295244146438bbd16fe52bc2ec8293009242ccd4d8cdb917646da373c9f70dcd16b620a85ad042933562cf8e6c949f52145d68a4f28b1321e5bf80512d7a3982642c05122bd31fe15b970e98b30dfc371c1cf0dc5311e95d955c9887014484d4be3aa1208325dec0511ef12ece797910496ff4e5c028962d22c52d5e65298c695db16b4828453d8a7a12aa569c76b10221ee252ec093018a00d2511c8112b8526d6cf086ac931b014477d4865a99a2194a144411a1ba1d1420890208fcf08f402980911c7662bc129890301d203b457647b180a603fcbfd8aec8f4b0144730479f9cd25a94736461d8d96469a2a3cb5721810b9680f99f080a311fc02840678b8208c2028c06700a226d46d182e500a21872172c54705ca1ec45d987a500ce01443cf898d0bfa4ecc14688a52b320aec9f586650fce0b14367890b1b591e7e2a387a500ce015c02882e5131a17f4232849d0d9e34b46d68d99057619946d287250fcd1876c7387a48a8f1e7c2a3861d0f491e7e2a3879e936b6544afb498d80a257da2a3c0510f62019c2a386212bed1ec63d280510da63aea3d2c067272e01446d4479f80a226d40288daa8c3b1ae480c454780a2345228ac093018a0bac447805706524334c5785f12bb9128e3019768875b34f40bc8a5c86bb0a341814333a22e1afc88d4275851a0c1a034c5470b2d019e6cb80518c3a01442b8833280a3014419982eb11520b9413a847708d60d74003812f2e72008c0348067177e145425181670f3e0eb40bb8c71322a3f823cfc2e504ea0ccc23b846b06ba001c0289739025e008c5df85150946310c024816729420a2cb97806700d20bac4548be3075a13ec9d4817709b2548c7f1451585d622a41618c59322d128e251861d00a20ccc235835d000e5ce417588a905ca09d423b809d107a1b3c42491e5058a650c9fb8c8727310eb6028846b06ba001c09783332e72008c5df808c86bb0b9423b851506ba060c865435d8a2a0144172827508ee1e7c251808d05860d741d6883d32c63f823cfc2e504ea11dc25d84a300c61e7c51183bb0576027441e8fa50d72212445991e510fa0b140e2911d222a446c7f085372b7a1f3c703479f8a2a080413a84770cea1f942d78eaf0b92321237fc79f0e160d541c283e08a2b0ccc13a847700f21b3c28a833305160b9413a8477223a0aec3329947058a1f9a028c61d066615c437f82e50f6201440c4808c80a30b943d8803f066618742358051000e1e9423b8099107a21248f282c532864474367827480a31e9403182e504ea11dc25d87b1007e05f45fe94c5038a1b3c0289115223a4bdc37d911a80a312ec17287b10f4a05f4031803f298a0714a638bfd04021bfc23b805108d6070c88a8fe10a6e2ae4af2811529e11ec623b8f628f4b1874199857109451bfe30e833305161ec4199828b08d61bfc172847715a61e923f3c2e5097647548f2800524091e96199861d05161e943d8c5fd0ae51e963d2833305ca09d423b828b0576027441e884923ca1b3c162994722391e96199861d2a120a2c13a804905ca128c2fe96c3269e09443b484e50f4a08e418d811f0576027442288411066215ca9e80db0d9e3a82251c33308ee128a30ec33305160b942358b7f0c3a1ec43f38c47131a001c66d90e3031e46124c6c1850306271487547e78f621f9c19947b18c3a09d433a82e508d61ec463f8c4719aa001c878898d177a55ba66ac17d03063d6a63fc7b10c3a0ccca8482e5188e3b6c74f47b1866609d417284bb08d61ec462382bb0cca31fc003892b058a475401f8f8a98ff311c30e82e502fa3e2a495c28b31d51ec6199861d2a120a2c172846b188e3a7c0be86ffaeca001a30ec333051611ac30e892b16fe1ec437f8c4705ca09d466a809d107a210c424920d10fa65ec0e286b90d9e31fc8cb918d23324bdc8c24cd58dfe311c13a867521e20b9237fc7b10c3a0ccc145827505ca12ec225846b2db20094b9c8007188e0aec33283ad013a20f4424882f10fa147c0e2996f200d105e1ae8843241a0b0c2d584168c3b1ec437f8c470c3a09d433a82e521e202745dec83d109247941628333051609d49f48f388dff2ef430ec46b000e1ec437f8c4704ea19d417290f1013a210c90682e504ea2dfc63f8f8b007e2dfc19982eb115209d433a80790c3a0b9263fc5ab082e438a37fc46b000e1ec413a82e5188e0aec1d6900708d6001c3d882e504ea0aec04e883d109221f40e291e5058a1b3ccbd8b7f188e0ccc17588a905161bfcca38ce920be46a237fc09d108621c414585ab328e1bfc8d84c558d963da25decbbd06652dfe13a847713a31b2c88b43338666274462a8b7e93a325f44e84c558bfa5b0c1498c552b7e539c07a975898ab17f4626c293234131262e18a428f6325f413a80790f61311e36582749887063c8654bbf8652069cb14433385ca0ccc621897d188e65445df818b214d311e4be8c43066609d4172846b177e062c0b8818902fa41ec0038c47095a14c42f490c4988f1b2c85a498d84ea1b2c7c546ed8dda2632621c33316fe) (q (ReplayFast.packedGroup 6 0x814d4e4dc983ee17640df92c12976470c51891b71d6a43840e68dc8a41348140e5916b1db219a4b1782eb12fe56cc904921324520a24cdb85131402166435487cf08820c22914d7dd0d19484e8b582eb12fe24c490981f4a41307dc0df92c1140a170c1518ae8a40b3b648b581bf258219a4b1782eb12fe52ec902920b2411484e1a78a20a417014c011802f018666dc126832706aa65849d5520985d625fc49f91c523460c9c18683712c5148168b58ed9037e47fe334962f05d625fca5d94412fb2127c8e280c33379471602992e91d070d54a6996e508e137c6c8e8df1031a3a0a5dec1db0a6e024cb17815f31e24aec8598a67071208a48d1830c83ab19a4b178bbd238a07528f7c0493241477e8d880f101052dae5b588b4a3af0314175897f061a0c1c8eb967f01fe5ef423851d78a6e1f3c91e871503d24f628e6c0c52fb2665c31651b5a38a46d28e4c4890906361a8e3cdbf090a44ba8e2c33b23422b348ddc2470d1946d6334962f2386075634695b32556075418651a38512534c40b4ed9a36a3a4e7d391a2977b357c334962f0d1a56cc12781d505ae07645de41d5b36e229c0ea4d5f8cd258bc00d802f0192033412682552d920a24cdb99611abd372676c8ed31d2652bc6e451b5a36a070c8dd91c30e971a343a58acd05124d728e1c601048e4a5c186474b8e961a328ddd1b503862d4c04691b7946a45ac51c83b9073e292c4538a3aa36b19a4b1782eb12fe32dc8d1806b236a0cbc88f832d29ad46d614591a100d63abc0498053018a4ba4334962f05d625fc8da91b0a3430b5c8d051b5a9760a2c65b82eb12fe19a4b17824f0c0251e48d3806b1e6d46c6b4696d126212dae2059a5116d5469e0628053349a04028d1d4bb2ee92a8e510862c95372a6c54083b9073e2b0c4538aa2a34355741fe8304a2eb35b42418d74a2d70b5caae83fd06112886334962f22420b5c5105121af02534c238511f818a024c197832728f2548ca9c94d311ce1a3288bc8e721d72b3434647c5a3461f12868c4850912433a862d7e92221420e3bd838c81c3038484150b3a576228c1c64d23830e06346914ccf83ca1f642cb4a05940a16746675081809a06649f7503d8b56617a81cc4092b854096a3c94de9fc729e453d839714f93e96ae1955c990f12bc643868a9f3f07340c18a169f33637c9394f97981a3b827b2c7fb15813d6e2c784749e8b16ac70a4f2780b60d4a778d083295242520fcc1f901653b6e25e88e38b3a238a760d50921253aee00494c49d5f011c52e4ea1ab3e588c41e4e9f8a6e299c95d961c96b365a4929882496ab2d5417d8b589d370734b834b3189ce2cc4a574af79066476c57b4e3bac425fb487e48d79dba420c8648fdd02a643ea387c90d11ae1c3a703d0b1213a5f3c84f4cad89ce32b2702ceff22ea3fec0e798b093c327848654d998a42660a6cbcfc9217605e4b4b95ee9a9f3d741aa4cd1867e145a63fc1c1199a24fa623c4bd09823bc2527cd4d149d310e16b842306112ece2de8669263a1f3c580826d2f320b7a5d6d0851c522d5c7e04b7faf0a5f125abc04102a12cbe48c835494af4e4c0658034949f12cc0cb8a56938f10cc2e045f98f5217e24dbcbad149d26be907869e8c5b1a34ad9957a8a830124097974d03224fec0ec8c1e853748ec14d446b9efa61a479641739f62353c82a81731e790eee316854085370144730829b07762dfc1468c0b0bee5a94a3f9a9a87770a6c028846b07762dfca5d8669286e26bc25985408777310c5bf89c700a2437414d94bb0cd217dca1b96b1051a12ccbea89b7207a441c63f83bb107a3f7c4248b2e936f533c41e865d109209744db49c780a24374a5d866918862dfc028943709662d5c5d9883d1092271a621c29b297601447d399fa977b311c0b24bb3856e38125abd053220e45ac15b8f2696635bdc2a849c780c6014423589c6965f21f48f281c5058a2c8629b955d2576569a50bc5a72fc1271e4e39051299664f24d7d8ef1dbd0a6e91d829a90df05ec6fe47a5917221ba14dc29b0f4915560e68a16853701445de829b1886155477d89af00a22eca4d7c0510cd2180ca5c997f21ba365c7bc498d82e205dc79649759e5e310a49ac03f32211ff64d786ae8aaf12cc34589350ac515562aa8bbd00a223245ab4555977a0a6c6218cd10aaa0144334898d19d2180ca5c997f32d6518a2aaccd118862ef414d84b3012a0144334809111ee213c298852f009223244ba8bb521ba29c41c8841108863664a5494591696171c2aa8557165a2cc45908b2f0ffa4d426ccd03d22123f7c88885a730353346668846b2fd933465de829b09662ca62fb944092eb12cc47b852f12ea17bc3008b28990b4b8cc344bbd80a22ef46ca4c15a0225a625dec47b177a3214abe8ce898273054609870a977b14fc5de95e916fe17dcb2c8ce8990f36649f24c4d8bee2efc0178cd08537014484d8b7f190a321c14d8051131a518c0c785f7189a4372702d70f23c240f24e3d03d29964422153c1e526450a6e5bf94a900a244145bf8c87190a0acc023809100ca2274334962f0536014402091e1108a210c4198871241a41442fb82931f565bc486e82a72aba02e40e296db17262b643e79168854f5bc486e8185008e0244032889d0cd258bc16282dd02a2271c7fa80c5006a08e4153837d3412) (ReplayFast.packedGroup 6 0x18f4346874124ae0be4d4e8fc9038e3b3212cc01d062619a4b178327022e09f412d835904b2534c9b6415b82b643721acc3270626534c1978053047e60fc09598410d1e127c06189192411096600e81170626096413ec6692c5e32dc2579459190e1a2c278868704ef1c84357425b803a0c9c18986692c5e096c0618a5106a9096e08b801d06260c9c13b86692c5e45d413094d300a603ec58d825b006a25c44bb894b0c725dd49348d9a84b70c4c19386692c5e096a13bc669022e0074189832704c258bc65b864904b1098680882610539096600e8327062619a4b1786750d2e09dc06180c501da0d549608a3f04b2186c5228a470e3a18ac2e54277864e0c4ca6980530226096e01591c48227297401a92c1127d0076334811702260d0c19d840511d600741ac8113022e09dc1a188eb003a01ac86e825b04fa11c41d180c501ce3ebc51f8a4508b618ec88543a380a6040476c868c84fb4374029866901fa20646ee922f1f5e1cb485983a2803b014c563801c8227045c0898ba111d5044e334962f022609f40298c1b22ea540cb144113a8ca13ec13f828f333e1bdc0358053022513ee029984704a600bc11d80f93072535213ec053022e13ecc2388eb04f913ee08b928d09f509f6029801da9ce094c00e8b1b091d09de33481170cea2ee4475827d0676101413b977506b304bc1168321884e620c1fe955c84f3620c357427784fa0cec1a4834b022e19d45dc88eb00a624443468255003a3b64b09425b8cd2101403c805301a2094c041801d2e3248bc85993752582190c5198a39148a0d6438f832104f2221c12d8875146e09dc1fc88ec880b102420286ae9223014c14e8253005e687a13ec1170cea2ee447586692c5e014c13e825491d719a4b178053196e12bca2c93a7190e1a2c278802b15f61a1c1298b5f24892216a23847084c34744130486f905a1d46649907a8d0f1cb493b4649b52a321a089c0c32dca04ac089811c89f7014c06881170cea0d5c96092c7018a03e4974924486af28e45228a3d0e3e0d5c1908887110a23ac48891bf148e186c1da8a4910121d4213ec02f0476014c74198392ee9045e08b84fb04fa46846e491ba89f7045c27d82eb12fe19248da81c08c93260c86e874b022e22eca5d86870bb2091c3248cba906f39b48b98f85295e44423a5c74b1cc606346f3474b831e06247bd468791760c6c86e868d0e961dfc5668ccd0512190c733910b1ff60104444427d822e13ec7d386692c5e0bac4bf920b064e534c13e923705d625fc334962f064e534ca5d9441093e20dc11f860b912e123eb0f899684fb0bac4bf86692c5e045c19394d3297613ec8ba920b00a6260c86e8cb7223e03ec9288b1b02b609f447392290fda26743ca876b257e4d4213ec2eb12fe19a4b178327241652ec91f944082b765044378e62822f13ec62184fb13064374334962f05d625fc65b827d0d0e180408b81c10126357ca3c91a329be2ef418695870452330454d4117822e4374175897f02b6282c4538aa3163a4ae421d860b2ab9056e08b86692c5e056c4538aa3163a66dc95c843b03be3e920adc6690fda5f0c0ad83a316fa33320add62f257649440ad8b5f23465ddc2474a0baf8628845058ccc9547229c587843b16392886be183a324a2282e6af815e8d0f09f427d811713064374334962f05d625fc34681d52bba093c45381c1336e2c7421d92b92aba3a4cae1427d89f63e9c4c186692c5e0bac4bf94bb196e014c905920504fa18048ba80ff0d0e0a24cdb91a329a61fb458d922924121e543b5821d14164312343c05301fe0bac4bf824d061a0c1c01284350436484a13ec4fb297619a4b1782eb12fe482c34697d92bba093c13e99b7276a4dfc3968a21241113ee4c186692c5e0bac4bf8cb722d613ec0df81c30126031402992e90d0e03dc197832728f2534c473868d0c5a4734bc0947d0e161e543b58441250617145ca91688d0f13ec0e1805305d625fc334962f037e03148b580931546468c1268025196e1804a3c868725d252ec8eb830d060e3994b4683712cfe1c6c90f85c30e86208a732c2eb12fe19a4b1784fb038606fc062916b01262a8c8d18053049a009465b9229297648ba551c4fb037e024c0e18053018a4ba48b582eb12fe5f645514cd59cc6335473244fba36e13ec92c91c30d19496656692ab2d41491ea3c815ea4830a2c8f751ff86e2020a8dbc4fb16a6260c8db90dc96fb357c0b144fba2d6014c4c190dd0cd258bc175897f297632dc90591ff09f6447c1938faf24a2534c47387ed133a26641cc89a113e6204c5af8e8289f7014c175897f0cd258bc905810123fe18044c190dd297648bc27d90b316fa3ebc8db523f893e471291bc09711cd48a62298470a4276584904d7bd02392c6ea838470961f1a2462e92a110fe2c0e015824c87472c6c58783a31605481602982eb12fe482c07c917594a24ed2868c7cf0b7a20aa749c51308e1260e74989829db31cb4bde4dc985ae55743e89288964b2cfc3f78b4293632c9458483991659260e76c82eb12fe52ec65b916b24a248149048601130626c4024806b051613f46e4824d326e535a6e4c6692c5e00bc01586e709361a24c2e9864936348249028ed9037e4b04a5d91c3236e26468689174930748249028ed903963722323c983136226444ca89a10c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c1dac88b08e10e5e4169901110e30b47ae42218442057c666864a846b2d4c0e18a4526d2305451988ed0c7a35a485086df090a178c480403184b61a34334801d022e0e5c0188ac7103e0ed40e08093102208d40aa8157290a2064130837706d2244213ec27d1fc524464cb8c5104fa186a408cac70cd22044b638558903f204c21c8b5f05390ed601883970d1a19a411b881116be0ed21abd66f06ad0ed608b8ac70cd258bc8088b1f0f2a42cc5ad8b1d0c3500c61cb868d003a045c33480310382207c488821b2556204c21394e70769244600e81c1012619a411a8157290a093c45ac8bb091d207e04987a10cd258bc65b881b1032587ca3c9485132d00c61cb868d022e19a440f8237045e325c4098b5f00621aba40fc3970d1a19a4408881f10362d7c35788b5045923aeb0f87d6916b045c018c03125950e5e34687950fca007408b866916a6070c40c8a45144a22d4563826106ee0da41b78a49147228f431c8bdf072e42cc51d48b5948a28cc31e88b505f228d245acd692052048c7a8464b932e18ec32547d78fae30da443c829105a1f4499b48858036540a43ac8190cd258bc65b824f0e5e4d74c78486f996e19a438694790e1642cc61e48198cea2e845d747d7a17e37b40c68e7c80cf045c56388a7247240cc0eb853700cd1dbe02094388a73024ca0a83198cd258bc3d0879528f242cccae40318cd2007465b962f05ea229c0188ccd0c864e5c4cb403183ae40cc0ae85390ede0c640188b4e8f63318401a4751b07e11c4991888a8e874ba438fc165257642cc357838905bd0bd6202981885e71c7c17a82f315e51c7e57782fd16291c7695d88a324a11bde37b8b9910122e3a37ed0e91be2190c8978dbf090a45f237bc80310021fec5c646878fd220045c84649a392471a315cb4f02c904164a2897712ca24ec96281048c170adc71445cb8e02145a158d0b1056243a2208c53530b90eae24c90dc847f07ac5c0413f8e8e1bf2072ce9f104d038e751946b1049007609f801d01ca19a41a1840500d632dc986974f037e038c0c886f12b6642ccbe9413f81ca01ac00e866900a604fc07480ef047e020a09fc0e5027e0cbe035930c84fb09f41cf967084fb2a5c1d58a9e843b2fdcc63413f803a03940df8093347a19a4b1780c500a64ba40358eaf1e6e46c2072c01d022e0394563813f01ee5164305420595621fbc55a4191880a58bcc788389216504fe08b80e50cd22b1c19d8349043a0074b178053196e094c017802b190e04fc190848f040a03fc113875d0ebe1c8cd1d413f80a6045c0728ac704a600bc10e801d196e04fcb3d80fe827f06fc33484052c5e04fc35783ff31e25f4c3969638827f19a43e892bb0fae5f4c5f5963881cb045c10e801d0cd258bc65b813f01ca0cbc19380e901de534c0c881bf0d1a09f41dacb5f1fb21aba13ec36d15a608d20c8c32f331263c2072c117043a09f4334962f00a603948ba86f703220ed41029676832319a408b8053043a1bdc00e80e50322494413e962f22ea04fc2e580eb242a0b7caae862b27b22ecc3ea835517d61044282848e882308a4208462ba4a218ac32486868def0cf411d826104a51a1e1aa8505049d1926808848e8c5708a45118b6b0c37264486e45cb81ca045c10e86692c5e45d49bf4259a00244445ab8e6c827f045c10e801d0cd258bc09f832729a609640df84d308e25e047c8858f16bd134e05a944884b30874334962f064e03a4029809325d2448209fc117043a19a4b1780e522ea04fa10ec34504b104fe08b827d027e0874a838f5d0409087609f80e5003a086c0c89251022e19a410e81e31766134c2accb5f05be1aba269c7d517d610465b583a38ea2437210ec01d027e045c13e80e5043608740c892510cd258bc65b83a3202207fcae68071058a1a34208882b09a643745d690dd1536335415e8fe289a726442698a9a88231aa434384d708e90e8e02986692c5e094c1bd823b22410d6643790dc827f045c00e80e50322014c33480ff2cee008c06180c704c20cf409f82df03fe55742c78470827f5aa428b9682821b20b43e5946a81cb014c00e8117196e06fc04980c525d20964072921505be0434aae8b2101fe1d0c92286f529ce46f4238410d837e0314029809325d232dc16f955d25761d0cbe9872d2c75039608b801d037e0314029809325d219a40ab948501ca4914086813f06f2123a12cc339053a301a102c3b529ce2c6a072c01d037e055408b80c500a6024c97480e505be5574334962f0f62055ca42824f20220a741b781fd0faa1f3c5f5977521ba104445a40e58cd258bc00e81bf018a014c04992e90f620554038971b03ce221200ec01d040a0964072825a8627275c845425b80d6535a12cc01d062619a4b17820500d60964202832f00a6045c65b9247047e096c097808884f342d4718908b1b2e3b3212dd2c104b508fe11f8035093e1a3a12dc89700d6020c321855911da42aa102c2590cd2101400e8327065e045c10282790cd212bca2c868b0e7a096a13cc01d0cd209642028117040a2b1c193832f0cd21a3412d921f091d096e117822d103e2b4c13c4205822e09645638669080a007419783132c5e32dc12d80c5018e0394960870b144a29145198a310fae18f435783f9147a23b4102902884b748541899247258228cc51892c1148a) (q (ReplayFast.packedGroup 6 0x34e069827917c23d2a1adc7cb0fa25b24a6980350196137c6a7435994de0be461c432f8d061694c22425b822e00ca11ad7752fd23d8476f8e451af644248ec8fde845b2abc3fb8ac4843310bc1ed84030eee044a08bc8070fea2b42089c42f16fd042e0dd83c731e1035617c82f114d500ce7b28ac2803b48ec00e860106c60124067810b00d604fc30185d9022e0a6c334803313ce044c06a812d32620cbcc1f40d580d6012409f8601252e180c2ec829b01060904197983f003e07046668c7f09fa01e408d8a391492289451f8a4106b60352019c01d06c6042c08b80330469033e90f806b24a6020a019c06b027e01243008cb70cd208744f88331045a04b401981c10432089c0498067282a126c1c48751102d00ce116812d009201ac30185d90536096c120832f06b211c41b284df0066033a12dc22d0c0201ac4f88331027e180c2ec8cb7053619a4662832f044247740c88ccd0e3a23b458e907a845b01ac4f88049027e180430185d9196e0a6c334808304fe0904197822d0382024c033801f28f2205c34483551a9a05643f8422d809208b41ac8405123260fa11ac10b06c6012400e8603022e2d4c0e1825b046a0a3c1208359122d08d627e88ed046900ce120806b027e180465b866928f200ca1cbc06b027e0124a0a803509c2537a1c4c09304421d0a1acc4fd012633344cc89a113460becbcb432f8cea2ee4454889313a6329c5d199cc865b281486e415d80d604fc024808908e2090408d983e82170d8c085811700d619a44f3832f0227012421e931520fd042e1b1806b00920074300815d048e090c52e808326da0cb4085811282bb0d8c035815d0cd232dc00e8601198a0d6498681be86b301ac09f804901263abc0629415048206448ef415d803a180c1b180490c02045c0ae92191bba04bc2e483590d124a8443f922f005204021acc6692f86469c38e8b1d06b105761b18049003a18043018117196e19a46ee921f025e051c34480670e3a4b0458e815d20f5051e41681471049019e035813f01265054033437795ca2cda1bac51102390dc6074822086d34aec2ac4363803a0d5e301842484df258417d894e84c309841378a9d077a29e2130ca39146a0ee45254221803660820aeca5b146905560aa815d07620e9454f415d94f60e6c53e4155947628d41cc8a3c80cf024c8124033851e012400f983f063210140b040318ffe088200ec06700d6007401890eb00920a3c1b580828063019c035813f009200c400e81170cd21a3c34695b304aa127c01780330386070410e83630e8500ce127868d24f656cc3349539199a1c7451a8a451472292451d86390065019e0ae8669022e007440c8ac704c20cf40aa803100ce070c0e08363242a0d5c2824205840a20243fb8ad086af0b7caae8a230ed616142c3992b33a1019e0ae8117158e0554453806684371d2c86e406782ba19a408b801d10322b1c1308369006248c491c8067199a28f45248a3914762024724406782ba19a408b8819158e09841b4815500ce126c442953880cf05743348117003a2064563826106d20dd419e8155006248e410d867510fe209ca1a83e706ae1abc5a9806705bd0886874821f856229f4c7e8a8682ab19a434584af02ba045c00e8819158e09841b4837506ee0cf401892390cea0e8c5b592bb071a1abc3ff87010de20b7c6f8850300e202cc105815506ad086e0498c7e82bb00c400e811702ba086c1109367043e08ac1b8832126b5088610d82210bc61a3218cd0b30eee0e245af92788443086c08b801d00624884b0f87d711da28f47a38a488437045c00e803102ba088418c81c104361a34c5d88748633088408b801d00620c64955824e863319a4345849b095e0c643258ccd02be05845098b4e863305742028223087e0dcc37e88eb0c81088608b801d00620574334962f196e08840e0831906c62064127872f251651e43b8935d02c90d8e334840503b6075cae18b5f25961aba18cc01d0442070408b803102ba19a4345849b095e22d45288669169e539c2388319242a1c7a18cc1d72596485caae4221822e0074018815d0cd208dc116822123a62d7c35785c12d524b2a110c117003a00c40ae822d046e19a434584af0b820d8c325415d88862d4c0e188ed1466291451e863d0e8a40a2018c01d0cd258bc0188221009201ac18c837504fe3acc238811125a60e5c112821f084e30ec9158315282a057463f4397844200c400e831906ea01ac23892d302223acc334868d0f421e5490f90d12166222c28b973d09ba474420299c70cd21e5402490b328ca13f465b8539199a291451f8a3b08b6278218cc2210092519401886692c5e007408b870d0dbe04b418c8c3b00ee614a18cc117003a00c411094650dbe19a4b1783190382089c10c83970f421e5443743198442045c00e80310e1a32dc34687a10632487c66688ed0c8642aa36fcb5303861b7c476826533951b7e27e8235af2e28fa110c031022e19a4110924506ea2b1c1a2826084431a5c33a8117003a1f9401882350cd2088410f8427242a1a34409855884431a5c33a8117003a1f940188235044207041138219072e178eae4824e872f58ec416882911761f443e58b4f33a1088600e803104421e84a89824e84431a5c33a8117003a1f9401882350cd258bcb1d868b268612bc5d783970442) (ReplayFast.packedGroup 6 0x161c2ca410b9f2a180465b866902b218e2033c0cf080600cc00e8f950cd2042c033828b051e09fe4f3844480cf042c33489e700cd09de1e383b1077a673c82a423b8aaa666475c420984123b8c82181c71fc908262aa8eb703923a9a033c01d080601240198f950216033c035806723fe1112033c01d00663e54201804932ce3304300810b1366033c2e28cb700ce01ac09f946500f219a4175960b08521574ae2862f07aa2d7c74184fd028a2bd43f58b43167e1fbc180410b803a00cc7ca80cf0b8a100c03580490216091c12092b7047609dc1cb8029275e25ac4a2896112ee082440587c520b509de3ce838507b508ee14582411f2a17143348cc104761e74bbe8277072d08ee7ca92b7048209fc123828b07b61f7c11d875b012227e417789d882b30124454826f2829042e00e80331f2a033c2e284030cd24864660810b2342101417a82a7009232dc300806721620a8c5aa410b996e180402480670216659c035813f0cd257143ce977d2d922d7c357835501960e4c4c7830d0ab21c8447b88e709b20f64b6881ba8217012419d832306f60564099879d07260f6491d81ba819f100c3008033003a3e5433a80cf0eb2042c17b841f07722334035813f0cd201dc2c3983f2d0e077c01493d885ef3e9cb858cb70c02012403385d900d604fca32829b0cea0fd417b83cb062a1c243818bb91152224c4e98ca7338a30cc60943cb84fe0124035813f043a19a42c39687005257143ce96c90a1a178c7d9858b0ab10bde7ca866932ce161cb43802900560934b6c84fd29f65b243ce84110faa0f2c3ad90b104d626544cc82f713410fd6024806b027e0bec1208fa71f2a19a4348879d072e27fc2c242fb8cd2659c2c390272d0d042e00e80330806042c7d3804900d604fc10e841f05f50ee620f804900d604fccb3807701050bee33483b90d21042e00e80331f2a1704201804900d604fc10e8fa7003a00cc7ca86690d22042c3ce83430832156211dd4df0ef60e5a0acc24d07b600ac1c9877b29bd042e00e80331f2a100c6608601019e1d647d3806b027e19a4348879d2d92042c120839713b227e44ff82fb2161042e00e80331f2a100c30080cf0eb201ac7d385d928ca042c4ff862282175c2c32490b0819f486409a40338c02100c035813f00920074334849f09361a245e58033021605644e085c90f9e2d7c067875d028e279c38a815c819f100c085801d0d1201240358bcb02b21724300842d019e051a0acc06b027e0124334815913ce089e03b808482b301ac0249931048e0f8c1138084826b0a3c191842b026a0dea085c40300661a24300801d0cd2042c11d875d02b2279c1fa89cf08890fd6c87840282b301240358bcb0d1212dc24f8601027e519465b9931048e205c1ed8159018e030cb648385307d0d6e2899692847700742018033021601240358bcb0d1212dc300813f28ca32dc19e833b051e5c3419191ff04750a9e15386d70db6458a153d0c72135090e0f687c884770f6c1f181592362066c41a415987c60f6c27e977f0376299cb56926a821701240358bcb0936127c09f85f91f4e0a9c26e92190faa5b242868f5d0b26477427081df307e0d54215837a806700740ac8033138e170a019c6010c86100c3ae866902b2279c024806b17961a2424f813f0066042c222882306b61f2c11d96c906aa1444b09410b8066190c334815913ce100c024806b1796180409f9465003a5424145810b0652482cb6c8cc506aa46c409592092fee07da085c01d0806190c0ac84311982542401986010eba01240358bcb0d1212dc24d849f027e519465b84fd0c961bac48b813b005e090c088810b07c2057c3ef814535422ce45a18b3515d20fd45a0464ba482100a019c6010c860074201875d0cd205644f3804900d62f2c344849f027e3e9c2198cc100ee386413f8241307e24647ec8033025b0bc48584077825a01dc66291dc8c870564201806b00920a3c8ff4159880601240358bcb0d12126c24f8601027e519400e86430eba05642e085c3104a23bc1ad87cb0fa213f4017823b2d9253841aa41598c02190c00e84030eba01240358bcb0d1212dc24f813f0cd220b432586830516091c13f881707b60f8c0ac87df03761abc061950f1bfd1a0e32586010c860074201875d0d1220b4024806b179604fc33486830dbe0ca40958cc507b60d543ef88a28dbf04ec08896128d0747bc201464b8c02190c00e84030eba1a244168cc10dee12dc24f85d900d651947d390b10c920ed440b46498c9604bc324464b9bb6192641b86d92331190e201806b0c8627c42e1464388061a2402486010c86033c41646438806190c00e868906460f6c147833b096e01ac09f80490cd21f7c90c855906f60874099977f2429190eb51801c8c8319a4b17868d0f5e277a31cc6e704de25847a389768bc710143ec85988b5f16bc4018809159d16be55887fb1565161e2998c5e85df0b7c17790b08b0b09bc858453986de5e22282d2832462093a178ca8105e22a42270c3230486092c59744dd893619a45af8a670d5e55d49654403a97610921e3c7c5108e416a1dec5a70b3e414a1dcd77d0ab10ec62d7906b0b4641a21cdd28325e2093a17ccb95216209ac57a82f916110e6632490c487135cfcb98426b84d6382c0b88f3286cb141caa1436385661e7a06ac0d51871))) (q (ReplayFast.packedGroup 6 0x432487d810d135e0272197d39323c50bde3348069060217dc19096a505fa1d5417b963b0ea60a6c00e96bd019e0a4cacc8049276619d43b2955d0ab220a43be82c50b861c2c0c888d706720cbc092c1251c710ce6024812f19b50cbe8f0883d1092022402c98ef164664f20c8c0cd03210c8603485f705fa0a4c32e80690bee0bf4149947f23150c6671c8ed521b243847e880410941049672c8dcd024a389a18ac5f705be5ac2180d6cb05fb0a6c00e991285f737cc0df88ed14860cbc84842f786d21c741a5831885eb01a42fb96bd003a0a6cb589441096609745808651019e29f453482fd01c10b7ea3f8ea50522093a147c10b02f205c479541d580d20a342fb91a12d62229c14d801d2d7a19a4a1b84b305e64d74ad981d50f7e0a3c17a41d58536007403496bd0cd250dc25982f30bee19d43b281d5199a0bd2147c28f031e0b7a17ac2f51ca644e48a090f505ee437217acc4705ea07ec8f8848519ee35bc17bc2b72f9d0bd676e8fdd219235e487d805b18b10bce89b8a1921f10bbe424964131923aa216fc17b1bf501a69cb8068859b00ac129429d86820d4414e42a7ab86102420380b6810701249418a1f29ce0de40414127824e31a2151d4e713e10a3e71c8fd102f2436213fcb4f01da3a7213cc007209909be0f19892821f0124087426b8092021e9c98086844f279cb17843909a50876024828f0482295cc1f41d18092021c5e4939283730e4c1ef9811037505269419231244231da092c1531bf50436721818f21f1042e72b8de502ea37ea067c0cf20f60acc71c4105950a18cc54340cf824a0adc7134069803a0a6c033ce3b2fda43d2014c4df005100ce9cb820c806345048ac86d9216100a608d851c803b19d400e8029119a184c580876b0cd22834b1785f7196e00c450087cf04ae195ca3f872329ce298c38540318cd2184c5068b012c5e17dca418cb72b86288c40788133136043414882570a222e2a014d6b1003b0a6c33a801d1c0201a4a32803111e6024401987b300522ee4454889313a630a41e88b5721b900a600e803111e601a401987a70f261ecc70092570f361eb401480910a5601ac09f8cb70e161434a7d855b09de164c033893112720742033c669006201a4035813f003a00cc3cd87ad196e1c2c286852b11e600a4a7d855b0bc6164c7ae804923ba69540414033803a12ccae2403180d2012400e8e010cea00cc018834706860d145dc88a9119250546558c2917e60f440ff82df059900c60188033003a019c63981490039019e00e8c7300d201ac09f80310066033c4f88066819f012420f8226806300cc00e8e01019e06e404880310f4e495c08293af0215041600e8031019e06e401984b30cd2041434741d193fe2b345d490e8820b00743d380690f26380492b802b00d60744123858513fe157c58e826f20f500c600e8c730372129c04780cf003a12cc334810500621a2a082c033020a0072018c1b9019e18043ab802b006601a4035801d1c020744123803116d63afc874403191fa00c20e8c9f100924db4a4841b980d201ac09f801d096632dc334934b2d0e0566297852d2d921a2a019c06900d604fc024801d1c0212cc65b86692c162ed4a84828b2d4e2c2ca2095c5006645ac38e8c73060a07dc300879b2696570c2e39a650e1600a401587f91fae0564cb0949102560dd20acc04900560934bff836b037220143238fb102ee38820a4c6690542110a019c4b30cd22ed4a20962f13ce31cc3008441051200ca085c94512c225743a28a031f623ad40e78fb4820b3804259979d11ee4ebc4bd8961128a1d147d88dc51d6a05dc1d7839d127e25644ae81b92506052407b88fd01a20412067cbb5003902164f3855880d30d5c00e86692929019e190843e806732dc19c8367270e5e7400c8b02803b19a400e840328ca0124035813f00665a94033808500d214e4067828b04fd033e334824f2de24d7495583c509fa58ec20894fb2d7501a6b5285c900925f6c035813f196e01a43ec810b019e1c2c2868590819f0cac3d783db08020742034d6a50b9201a414780492fb60fbc035813f1d260d52034c0492fb601ac65b9789049e5bc4195808302765c5c289806906b5021600e80332d4a019c13b85c5080601ac55f80cf15820124a328471010a495431f9741156d033e00e80332d4a1412033c4030092007401997db07de5a94035813f28ca32dc4d6806709fa141409a80cf02b247741aa81df27b2032c32041598fb20794085870b0a1a663a085c6690f3a0e14208406780ce100c019801d083e01ac09f83ef00925f6c8ee808480cf007401996a50b82019a067c32b0f5e1cda033c01d00665a94660801d00665a94201970b00ce3e9c85894650cea2a041b180cf0906042a033c067155e2024560406780ce007401996a52461042e1598e8c819f0acc728406788060124035813f003a00ccbed83ef019e107c03340cf806619a43478033003a4d74bc4840300925f6c1f7806b027e126c06781950711033e201946500660074b7880492d4a33042e0824f250601ac09f821d1f4e5c2c067810b07ae0be4203961f04f20bcc13586db1c060acc702410b80661a32067c403006601ac024813f07de5f6c033d1dd010500ce201806b027e012400e80331f2a033c03392190b920bec145828f021611141a183fd07f6) (q (ReplayFast.packedGroup 6 0x1ffc33a811c810f2ffc03f80e5021e1a3430086030bb219d4043833b0eb2044c2d7811d823a00c2089c1a7025e646a043c07f021e01240898135010d047640a883682271a343008756821f1a34301820c81cb1a34301842f2d960832069d8e50eb101fe5ff846f0d1a1804be1801d00fe12cc15081af1692269c25494970cda15a426d933133660b8c069842b083e088cce894d30726239c1f040d387c61ffc1238359216101fe34686010bde007408784a9292e0394171807f0856107ca69811301a5046e03b940480ff039400e810f0ee61a343009497095217bc30185d90eae33042e087ff00fe42c4035864902274704532881681cb043c336868d0c02525c25485ef0c06007421796cb01ca01a4089830304960c8caf382e929a611d426f92e8821f1a3430085ef0c060074348849f021e26cc2159875083e534c66085c100fe01dc70c91c1102e5c9cc1f407f80fe0e62069c01d30ea1a3430089b30c065f0c06a90b104b6088c114822b074e376c069815f02c2284c110410f821e1a4424f868d0c0217bc30185d9003a1d5c66085c10dee42c41cc806b0c924704c438816821f1a4424f868d0c0217bc301801d085e5b2c07287e100d20c0c3ab95e70ffe04365b2919881cb10bc346833b0eb20394182824704320212072c33b069610bc93a80858ffe0e62034c24105124704cdb824902362e2a00ec6750cd20074034829b0bee5af49d98765010a0eecb17947b01c2049407296a5019e04340c888a72e361d02086c7cf012219a42de81e3265a299c49440e581c201a4042801d0cea0a6c3b286692c5e51ec1dd96bd021e033c086827908861d142e4811d03da039208ec1bf25822c12086c08501c2527c086410f8cd201a404280e1024a007433a829b0eca58bca3d8fab276617dc5948641021e045c24d811c824b0b74617411d83e2143c39441178bee0d5412b9788821f01a4594849b0bee4ecc00e867505361d9404286412d620384334962f1f56078c16f9a9b0caa0a4408787d90d52181a087d55d0b320b742878b7681c301a4042801d0cea0a6c3b28669077617dc07089e7021e5a9408b843d06de0d9c12741178cd2043c00e867505361d94042822701c1043e0348669010a03844f3801d0cea0a6c3b283bb021e10fc1b783733535043e00e867505361d9403485f701c202141dd866913ce58bc29c9a4908890386042801d0cea0a6c3b286692c5e043c00e867505361d940c8811700d219a4042962f276617dcb52936b012251ec4db83bb2d7a047451180cf024a09e45408a7d065a103c070412584ba3eac9d981250522095c496806d113602e2092c25d269e626c90e411d80d2007433a829b0eca02141dd96bd0bee045cb5280cf0cd206443ca90b30fca1a5c08e8a8514fa2a2453d8a8306c21c441f68767314904760348085022e007433a829b0eca0eec2fb96a5276619a4048962f28f626dc17a4117832201a4042801d0cea0a6c3b286692c5e51ec1dd96bd022e0ce413b82790b8a0a9c08e80cf0e8a2dc208ec2932d7a17dc594879d2de20c545ae849b0ec6647c17c410d821a01a2085c10b051e05c47ba411780d20214086c6692766007433a829b0eca0244b17947b136e644a042d397010a19a403484b3286d032e08b8ac50fde2b02042c0690cd20ec408689e70536007409286750eca02143e780cb131610fc1b79a9a81971f3c334962f13ce4ecc2fb8b292d6214e4320849b0642111412795dd04ae143c06581df0b2608ac08e43b1824a04340c886690762204c04243b1832204340928669010a0ff4ae143afaf6662a21d6d86d0e390ea6c188546873b12943fe4397812a0eb21c4c53518f90e16d1b906c86eb064c5e1436dad4e15d21b4c62707d10c065e2830086c72decbdf4029803600a21add2190a0901ce039837486af200c34343518b522bb21a3c56f15b10d165d0869486871d1c2294231868a08c219cc8c9318d0cbe338841086430d9c1b6431d80863cd218cc05313250c060da863485fb012439942fb812227b217bc3490ba10bbe332885a85db10ec1ee4231869e0ea20eac093121d0646b588068824b043403485f70cea0a6c00e87652d62302c14695b331c24aac1e98dc92b32014c5e898a3032227cc3dc8125276a077c3b585990b2a3b641149474832301a42fb828d2d62207432e412580d20434b588c0b07a637244f98fa703a904369cb806905fa42e403485f705fa0a4cacc93b32d7a19d414d801d0eca19a418083212d4a033c08687cf2f562d7c2ac8dff024a434441280e30f4206443a0412587ca5eac03485f72d4a56649d98675053600743b286690ea608c4208812503221c2a118c81b0f2a481c65c412580d217dcb5296bd26864b040df8a33148a28f451d88ed063a292a086c06905fa17dc149865d064201a43a987550bee0bf414996a52b324ecc33a829b003a1d94197834b0fa2146c17b87950e160434a3c80cd0672138ca9c80f101ee31da086c29b003a01a4b5e83010bee0c84b5280cf024a0a6c00e80692d7a0bf414983010bee0c84b5286750eca56643aa832f0fa20d2c28d82f710360bec067877f021a012433484052aba0b14118812f0382333417691448463478441e8089046201640b3831905de44d217dd2c105f606fc0fb89d4867322ec27e8b4f09c5043687a90f91c86) (ReplayFast.packedGroup 6 0x1242fb92b7143e4a0c0ef410599c61a3c335862481ab0474043812722f63bfc7338c01214101fe020945a80671b148bd4031810a007c00e82e3020a1ecc01894b9006642c4158810b02c100ce08280312972014c00f87ad0f661e6c042801d05c64ac4087807f01aa046c10194970e163edc01940d581aa081203fd4b900a61eb43d9879b00fe325c08d820324725b24247410f820a00c4029801f0f66021408785f70252046c10199708253007c04281050062043c2fb801d25620642087c7b300a61eb43cd801d256201fc64b811b040648e4b64961f215501fe3ab820480634e5c042801d00fe00c2085ca770d8e0b1c79140d586b20a44752407f80fe17dc00f81050f660074958819131760b7c065855f0756042c66987ef15120e94556407f803e0414042801d05c64ac406a860328b201fc276855b019642c4094997081ab007c0828085003a0b8c95887b3021e42c415880d514ee48e44a3410f8f5a1ecc087839b040a4aac91c824e821f1ecc00e810f025a325c4dd923928a603545b28313214104b6102927b25060d6413e907a820b0414042801d05c604b400f419185be0812096c5f7003a4ac42e08cc105be032c0964031a16200c40b0d1111cda46046008f04829328e451d839f146904160a48085003a0b8c00f92b1020a180c257945900fe170439684f1019655348588129853a0352082c085003a007c95881f1020a04a20a4c085003a0b8c00f92b1029201fc2e080cb216233041784149810a007400f92b102c217640c8814903e342c401890c483231c8c1cd4161a56207c40b08c97029206420f8ccbb024e20da0b0c161032300c48584161a56204a61ad8204823706a4cdf80c709de04a40804103832a0582042c01f010a17dc14682df3535033e01c80411af50216042957d020607c462e80852afa040c00e80cf02360e62067c01f010a043c3d9957d020643a400e96cb019e43148e38191048e09f20c8c01d06d20c120acc341027e2b34aee4103803e02143d984b3003a064464b820d0d1e1ba4335810323820562081cc97086a040c4cb420d803e064464b98bb010a00749588c5d0236083412380cb0ab6157c111822b01fa62f411a420d803a0c1c1b489968237108c145811b333a0c1a0c8c01f003a4ac4067820482b36a2c4cb410f8f661e6c92b88a7032e14c41a68de2810b4e5c0ac8085003e043c0c881f18dd20e62081c24f16c21cbc081419198ba4a8437c83990237108c21a811a82b30214217810fad960e62082c5c1192e032a042c01f010a0074082410b94921fbc5264107964a201c3fa8b4c820b325c072d2b10291021600f801d25620214067d27b335e287a043d10b0d7a443a042c5c1172901de36190ae803f5ac400f40699cbe3be48ae98f5220500ce36d86c5227e042c88740318d8e44cc2428dc2803f01dcace9a2b010a01dc259801f0066080c072806917120074043803130ea1a3434881f1020a06440678377020e33a2072c4b3094a0562043c01f010a00cc00e987500ee48d44dd801d05ce12cc34697c30d2217bca29866d03e201a41a1847500d648e404380d5216101a62b182290ad500ce042801f086a01a40198049051647d4cc3949080d3021434685ef084610d43f6801d08de534c03480e4810f06441bb8c8d21b902160428087021e00c601890b0821f007c04390e900ee043c1cc410d821a2f848cc410f80d612cc3468691095207c45b583b511cd00c601880511cda3c147979110810f16bc0439219021d021e00e808500ee007c043928309664864345866d0c362dac1c6840130da2b1c5a7960483e319b4301838d080261b41a692d9149d021603b84b30d1a180c00e89a72d960d6c04241dfa69a27c2085ce6b1e5e3c0a03bc01d00ee61d4085868d0c0226cc0ef411b8516046a0efc68d0c0605247168e16829317040654077a47601da093c6bd0dae429208ec6db17c21b0c861410f82920832086d1811e0a39b4c7a9110821748ec0858049003a555c346410b88de1a342f78077003e007408592390fda108c034410b803a007c03b923530ea042c4dd82e701aa42c483d819106ee284c130410b8d1a17bc00e8077086a108ca6980e588e6579c18340d3a106494404984aa810f48649189283009201ac12984470eae1d7c23a86f519a101fe998945880ef01dc3468601003e0e8c03f92f1048e16bc10f407f8d1a180403f87570b5d01fe03b801d21620b8c06a40778d1a1804301801f003a5b2c03b92f1048e0e643ff945516d62af42e086f680ef5b2c34686010bde180cbe1801f003a0c1416287c72bce01dc19d83ff0eb21ffc8748b6b0662668412c8b65238d01de00e868d060a1f1cb6586010c06034c042401f80fe007c5ff868d0c0619d4072810f024e20546368bd917ea3cbc625401f80fe1a34300801d003e12cc15081af1692269c2549497266201dc20f810f043a074203bc68d003a5bac1f187ff048e043200fc07f17fe1a3430185d901ca043c043841f00ee0474c1f810b003e00c4858897d106d042e0618bbe803f021c20f8bff00fe0394087811d307e01243468241003e18044d9801d30ea19d40c88105074e042c40a8e0302e233820c8c22904b50476043842b00fe043c20f826a810f2ffc03f80e5021e1a3430086030bb2007404392f1048e0f6c1f19525034e)))) (q (q (ReplayFast.packedGroup 6 0x604a1e870f11a217648ed868d0d1e549c3d78fff033e30c4c5d8b2c820b4214362910e8107080c2d38037040a04a425b960b2a92020c3e184c92962059c0cf810504323decc858ff68433112455d88b91e5a237cd064129840a00a43f285c5040600dc00e8219043a1af410f805d1cc21af42d387e5003a088c8b6913702526614cd48f7b02fa2d0a111d51728d9087e2d384c90892199c10f8e631b9e14840e6838e843f1124020821f1dfa3bfc0c296b10efe67f210fc4c9039a0b3c057884b107e261cacf8f7b330a45b210ec01d0432169c8b88e6b0a4201040c2821d1e0654246cf95a1330650e44218f830efe200c43897c3042a07140e4996f1ffd087626581cd2ea6533a10cc5a70f861fa48b88e6b0a42083602096ae840b00a43f285c50406169c01b801d221e441c3e184c9019e12dcaa489a71ec20604c858b43033e3f7a067c01d220e1f942e28e45030a148488784c90f86169c3f28667040a54246bd80cf2b4250e441e8803105e283cc3a89fa840b132476f81cd059e2d12101c029006e41420dbd7b3193504763b987db0eea12aa01bc6db006d043652984aa8217171c0db4037821600dc014801d0d86043400e811d2c161f9424297b0836f12cc0db411d803a1b0c73b410d8966393c824960b1b0a06cc7b694ef2b723faa085c0290fca171401b801d0d86042c086811d1c6a12dc4c784851ad5047636180a7090a48ec80e410d8d8612f42d187e51c9e448c82484b72c161484af58d852616269c0268167045a3db44b688b90816048c9be410b8d86042c36187e5023a112436185a304061214102960b1d02376472081cd030e04345c94205897a168c6bb8d051b66347c2098187096e14840e687a50429080e25e84850406582c73b42039a0a36cc25b95491a66050e0c080e4823b387cb058142821712f42d18ee91c9e448c82481cd2c1636149dd884d10e22e4c8f490d32a923db201bc11d003a1b0c01b90af0d86042a0a1c4851ab900de36186d5023a024401b84b30b4600a406087e5003a41248478c83225a54246c280bf00723fac0a190d31182104c0c18f6d0132048c9a0414389661eccbb481a31f0223c208ec7e5003a1b0c08e81430066014484c8485348635aa0f8c5c731a5050e08e86c3006e00a400e906502863c3c04681919f3e060c9474161907e533a0a1c6d508921b0c259802901821f9400e87b305425da4254865f0286465c14c996d11e23e040b381a3299e20f4bd3900a82871b0c041411d8d861b5401b8029003a4124774908f225a0734bb790d3030616d4bb18d84806f1b0c01b801d223642bc085d509010500de01487e50b8a168c00e86d5021600dc08e8363299e210c438920d0286058478b8f9f21dd05866e3808c828741bc6e3903a823b0d8c8248ee921a6448c7cf810d91a64c4a01bc01d006e047485b810d205a06140cd8a42823b64fc2428041231240647509064806f4124774908f224644b402881cd030a44042da8d8505323a84000803729b6047cc90410b8daa1f942e285a303ee042c08e8fcd1da24a8c816411d8b461f942e281f7023a247403c94cf107a406494a900a825b3c7494a901a823b297c2aa8ebd1d6202fc68f410b812a4124774908f1fd6448c8968051017e05acd3a84e92202361408f81bb00d6050a014c029025a4582014c11d0d8a00a2082cff90a523fda014c12d020a00a4ace8e608053042c08e812d02c204140f8819121ba11243e187e5003a010410290910992024433382b70406065cc4581d711d262cc01780291e9654940c4809f16762bac2bb883c84070adc3338fc1074214a4101420582163d045f1420382ee193a0f8c6bd12fe07c4101923b1c51080ebe0959d2f6a399a0f8c19121ba4b94ae582c5008205447fa4191803a01a484d410582c21124096811d0216064486e81f1040638a484e93ad180a3f047a58b670209080e26486bd1e82080a0f8c12d032243740b0811d02161f940f882b71c0d07c622490dd00823d040f84191821625fc096811d03223d0484d41918d7a32bc0c842039cce45b425b93ad180a167c5b380e51efd07c635e945b22d9077ebda97c083231f9400e812700650586882812d8d860472094c7c72b95047604286db003a04748b34127ac0e0b5416896a328910476085801d023a049c0859509003a12147a086d51b79049e00e90ae823b423c7a086d52259042e08e86c50fca042a08ec11d0fca0074659801e823b1f9408dc6751772007a087c01d1e1d043685b8d991ea5042e4bf801e820b02f47c440e58a422aea06ac48519f5032e41092a6810b00748b34083803a64ea034c7e50f660a840d7842f2f8a1dcca3f87fe8067047409380332141007e91d801e806351645ad876d2869007e0428083003e032c3d982b1216200c4024801d01aa0a4ca54816100a201a4c9092cd353503560428083003e032c3d982b1003a4e5c08640cb8106021400e82e3216233042e082f0810700c40248085003a007c9588083019604bc072879b0f6606a4cdf80d52d9265c206ac2030409032e00f80310106012400e80e509661ecc3d6810b01960a4c32b93d10209032e00f80e50062020c042801d25620074065855b28b20352085c085003a17dc30180d481cb007c0188083003a0392041c10b01060a4c752947f0545020e93d80828217) (q (ReplayFast.packedGroup 6 0x466a11dc6d30195072668581c91a110766803969121c505ce19c92d88197032c8b24153aabe037a065c2a305ea5e440ec82a1023a032cb0481b3009e4374a9982bf03ee08ec0b98153065a5c94513884b0246218c23540cb823a0bd40ec97910892032c11d828f058219e467c88dd1bf90a3e265828f0641032e15a811d05420bd40ec9791062a14c41988af9066a068c19c8295039a032c1168a2502fa398219cd5232ec25fda19ad791062a43749b0936486630c540e692d9045a4f5a196d0dd26d2103c52c40cb9a56032c6f343219bfa032c69d43158996179470941d9823a0a8417a82a32f220764b71823b09963fd4147c529051d0c4e149992083fb4f14a91984103f90bd6bc88efb05420bd417cc4b5035a4c2a0a9c1531a750bd60ec811c85cf69ac28384892e010a8615081a105ce5a22178c00124050b9e17382a105d3083436c9a4323290b9e150916485a33fac7e290d28563120c8c242a18da606841509104854f184c080847485430a848af42a3af223bea150d7911df6047422484cb0a42199415a82c72812002c60c428fa55a0b1c42580ae84b3132c14841a1851e09640d0820d80a24522075c06b01d603c4106429da32a12246d4429b8b4a418a085c61302150a4601c8f26851f0a3c0d082590d8e015c2fe846703ba466a147c1a104b260b213ec6ef0a8509ae225983284c3014472a425d84be47e212dd68331324c1a12cc6d30341092e26b9612849316fc0d78433046a5944b8c8236834345940d09854848f21ec34e42418b7e641c08341019116619c08042358b7e1eac1c541d9843a3982081c1d90706040a114c2411cc5089eb129162843f14840c285a12c2906869738e61043e047411386bb034208a2113d22330fd087e730821f046a365412393b7107a476c35d8ca1194a47ec2fe93c122ce3b141134247843e36549db883d226a091c08e413d8b7e06bc21987ab320208dc41683790279091ec37915e8483179477e4235843e047482885fd046a27142e18347157e19f48af85211cc2365401c96ae846b04e4ca885c3068e28b4116d87d1b29087e973821e84572be4b8b4229843a3c0a10fc11d1cc2632c10f4227a2d2329419a864522cd087e77d821d8996179210cd32f1621085e035925518c2083640b97e6840b012c035942d138a24ba101c4ad2c9e17a42199907162d07c6a0e95ab0a050776309997d282d0686309941714a211bcb9e819184be26d20b0d2232d065eccb9e85fd114a135c28b833f06960774a958b8682870114492411da15204748c74129b20a445208ec6d322c1042e52889b4820f1eac8fd8057095a10cc2f496510b7e14bc2969387105a4f7c11e8897249a094a082c7bd249e181423440cf85d6223c8fd84af0c06407caa64087962e5584d0a4069895e2a549d340318062007436d8076806300a4abe802900d21f940189a2a80d300a43f2801d0d861b5403480cf342241dc672808702163d6480d94f71d15033e03486d50d8600a400e80cf1596582c37294b520ee406c6de94ef1f41033e03487e50b8a00a4257801d134e1b5436185a320ca465c2fa868d019e0414740818133d237ba082d9e91019033e11683d517b6041a034c6c3003a0804034801d20ca1f942d185c1005212bc3f2801d134e10bc1164033856e3d3a014c02900664582043c2eb12fe0412041c1c71c1100de0c2960d241e2cc2019c029003a1b0c8c84029805200dc1018083010e00cc067811d034252c208ed0dd0b4e00740d9811d0f8613243628fc132163d2a08ec5a7214a3ffc7c193392a4d033e3f2810a8067021c0418203006e00a43f280850f8600cc06790dd08861d1425987e5003a269c5ba86c50c15033e82098d2806700dc01482030106021c06780850f8612cc2d387e5003a269c08e84430e8a29c45c88b330066157cb58411d8542197c26487c30892169c09486c51f81041625987b31ba6068c150868d1f021cc4a4b40cf810e00dc00e8104810f020c25995b7010600a401b8203010e007406790dd023a12cc3f287c30b4e171c00e89a71589047620985a71cd6060c0c88f032a12367ca67884310e25f9410b81c50392048c7ff92d91f05033e3f2810b0fca00742d380cf0f86171c08e41298a5207241c7411d89661f944d387b32f865da42b18b9d0e621fec1ab958d1735033ebb485d90f665f0c00e8cb51cd60c040208f830b8e1ecc259801d31a6158c7ff84e52a4e218422e4087810612cc10185a7006e007488787c30992021c0d98f61321656e47ef40878fca00a42e3803704061f9401485a70106007488787c3019e437425980870252024408e8ac4825339140c18edf02525d8c6bd40cf803a443c2648c6d06023d84c8581f11fbd020e91d80cf040600dc04190dd22be050c22481870f0e67f20a1c5a7003a45c47358521030e1e1c3b740cf840600dc014801d020a48ec0674129839a5c94a6c8a16810700a43f285c50406169c01b801d0106041409484c902c212dcaa486c5213a050c7a54161806e080c0148083003a04143f285c5025213243e185a70d8a42747148521030a00746cc8f4b02c2237c2be85810a0e07140e48fc1033640d457341298b4e00748b890a50a4210540948e6b030a0834cc1960d0efe3e0c4218871301616b47ff81c52f8665ba094c521003a32d425b95491f06) (ReplayFast.packedGroup 6 0xcb409741a58d960d62001c1791706000c75d418d8982531209ec12f05d21b4c097d09b027a48ec097415b88e25bb43d8412f827a026409792332c2244440ad8f85262e45cc8bf804521ba1eecc74818d034a40042938cad0bb21774990917c834b3e1498b91732222064c27e9a7e82b74c5c8b9917f2b360694800961121ba1eecc74817b149504be09e9233027a584404c813d262e457c097949f02b601ac1128228845f4f441438eb30fa6109c328882a84532d9c13d90dd045e443476f8fdf0f16149c2a788d9106608a2117cf79008645943c58ff50a4e02f42a788d52c32215ca0542258b7a064c5e081db2bca4aec533415b825e4c5c27e90dd0b7a527c0ad822f044a443476f8fdf21ea131c13542258b7a056c5b390dd008a08943bf82371912322c7f78f710a4e32b42ec828706760a4c8f18acd29cd08de2de815b0892527cc778ff5098e60cc8b24225a1ba3de4bac91650d7669fc8b38225268508bebf682f082b7064c29b81db02b62ae2097c5bd008a490c09781a517ca126c94e8237045e5adc21c9a5528090bc688686cd221504f609e909a8597584c1658eb2827b04f473041fd8c223f1a09ec099027a527c0fe8efa8597144c2868611059507f600e81fc8597185c61d85611f4509ee7bc84e7220904f609e909a846b12b4a0f9678827b04f473041ff8096555c8dc413da2d20264a4f8efb027a07f6101916682b704542c9413da2ca07fc04c9857293e04f421993430f5607f209ec2c127b6527c86e815b027a3bf475592f7038a08d474c8935108a20f441991db33b904f686e82c1027a02720add0dd27b626340ad8235808e146209ec83d23b6211441982c127b604f489b8fef17ce4bda0ffd1650132615c0ff422984f64b520ffd3db293e07fc780913d1ffa05e4a3141ff83fe3d5c89a41ffa93e3bea09ec7cf0b7a131c09e809d038a20f43d18ec883fb45bc84e91371dfa131c114409980c248ec04c41e180a2450a0ecc05122950266030946501310386257960f274e17fc12584fe81330264715809900c20764070982283b3398404cc099319602640fe806101c208cc0f080510db2451a04cc0610cea07f45dc80990966076485885bf0f4e5d7c4ed8af1035207fc84498ab1f7e69e47a441ff8cea2ee42df8af102ce42a42df84b30f4e5d7ca67883d1d8e4a547e141d983fa0184070809903b208d403080e103fe018433a8bb901c2007c22484b30cea2ee42df87a715e265e4baf8167035206bca67883d23b60b2c1018ead1dae5e9c15e865f28d259342ab42cb9f1e3c3ca49900a83b307f4030809901c2076411acee10406446a0ecc1d9046909262608f18846b120c8c641d980c208d40b381af032e533c41e86d903b23c2a11ac6751772007c33a8bb90b7e1e9ca4d95912c8e65e49c3968b2fd902660fe8099046a42a484390a70a4216741a699831e9a011c0978312846b02640fe806101c208ce80690aa81330184070809903ff3c241019190813307f403080e10132046e363911a813307f403080e1013207fc097804700a20c4c6268c3f1dda63d48a5409983fa0184070811b013207fe3638f8f34ee462204cc54111de1b1c04c41fda13607fc0fe9109348664f20fec1ff03fa01848b48065259e3fd41198f79046a0af486e823b8f525ac211ad6e9122908ce0328a9283ff01840ff86c122c507f603081fd2135080e16584cd0cce0acc12291d510960bc20ffc0e122cd07f677d80e122ce3004882412d831e2fa204cc041202a026441e812d0db246ba096c6d9025904f6ab1809c820f06740fe4061820e032c856405f89961684290938b00be23443309a4a80bf0734290938b030e234446d8849117e692c43994cb00be02bc2c08663042a0184aef83f30819041e0658107213607fc09e82032d360774c394203b05e426a0ffc0cb06b60cc484d413d869a426a016c02d210d047631d8684820f032c7158107023a0c54065835b069a0cc4811813d0d721b2c8559223215d04f609e8d65138a3b1c02d8bfd1e9904f625e86b90d9604f485382911d8d04f66b38d0d1ad235ac0c28365282d041e0658e2b06c20d6c11d80cb12fe42c41b1813d2f22421c3d584330b7e0d7c1018106827b08d4b2887270f5610cc2df882906be06bc0ff8249027a08ccc80926f15c254143aa84ef0fc6511ca69964924d50d8e1b0835b062a047411d80cb0662429c1b18161305d0d8e4bf83631aca00e42908ec71e9a47640c595f11f8620c441e81950cee25046c443639aca00e47638c4f00b612847e18093018a5cfcba343318662421a1b0c31501960d321adc31501960cb2190c6cb06410d6685595d7215d0cd65c180bb2e8d08ee065811d066a08ea1abd0231aca048c7a6423b8476426c8439951305d0d360289092868f16fc925819703ae622c11782330872498a11dce2b213641ec11d90a686830144d219092866b032c18a832d066312146b2432d8d9601448498321b19a42aa18ac0cb213508ee15d81a18a42167490840cb8342032c11d911885eb048c7b142a380e2184c98384750d621024c1541ff835e16fc3d5843304666404414840903fd0a86bd98c6882e7068c298817284771b4c11d4295818a62bc1c2423b83424414065c1a104765a2414a8293019608ec024805127a2452214ac0cb047660b2147c20d2bae))) (q (ReplayFast.packedGroup 6 0x84c08f97f71a6e603c984961a804b00540c285ab2b422114421883310e206e414699852db208e401282a505b202e4b778302854b44c415d838b2a7906e600a95a1108621c40c28051054216ac244912d21fa0b649d29307038a084cca2853f003a12e4ad08843241a02442d582011fce02fcbe691250efe07cca8589f7085206e200ac53f002a3844be3842f338a1dc415289550656392c039801d0d7e393a039ce4b0d96393200ac01500e63adc19890490df6411ccc2823a86633adc2608d4b00720074823866505761b2c8ea8369208901ce29f97c7085e67143b882a512aa0cac0398d810d96360c00e88ef1b0a1b0c6c340738a7e5f1c21799c50ee22554195944500e50a96028853f054a644a039d7c7085e67143b8853f12aa01cc195c28d330a6384ca387b4854b014c049978f018a5fdc1c192e916d24ed2039c42f338a0df4039801d09123b947f3912b098205e47a18665279620f2039c4892259005600a80730476661435c904684771afc8224073af8e10bcce2877100e6660402881698d7e43f2039d2e512aa572a00ac051002a412400e82d9208e1b3c825843106060a343659044802b0a84be3842f06c66714ab9877112aa572c88040039c8e14fc001820102d225fc00a80731a4e0ce4361848904223dbc7b4823b1ed501ce34b86c30d7e1ae4039811704c609b66c399651b01045e77299651dd501ce4bf80a700e6256c6c3823b1b0101ceaf8884310e216ac02891e9038a01ccb4480d721fa0e64620930724365a92039c2a12d0243dc6209683260e09b463082d52eea045c60596b10c220444039832b13bd005600a8f63054a361400e83591b061b2c6c042a584c63ba400e835906ed098e2d581232e22102caf88841107620f4424803f00b63034c6c807c802b0144150801504c63d7c7b68071274a0b6405c823f2712079ccdb995684c7005429f820102d2014401f911b003a0b641318d79274a4c1c1d781ed08520c8c6bf8f9b2efd098eaf8884310e2210441d803f0b5601448f48123038a4c1c05c90ff00b21b3c03e9a1d2205035ecd48360802b14fc10081690b5601440dd80151eda349c794801d017e3dac7b3907118a90056af8883d1082210c8ed8857241a035c00e82d9024e071400a4127abe2210c438845123d234da00ac03f260e02e487f8fdd00b20aec05e933f13362bfc152801481af00fc6c28feb024602f4be6971101ae1dfc99540039c8e25fc093833100060dbc13186b91ed5098e02886c3071e659488182631fd90e3e35f80511fce098c87e400380a2000c1c78f5f03963db21c7c38f000e41247d8807105b2149ca7f92ec871f01441509573070b01448808feb04c73f5490a4003824e14fc13183851ed63db474a8d271e52199415d805b098200e4250800323aa1b3c7b381c5058a35847b7438586b20e12131c263208e06ec15d8a3487171b3c162994722650e16bfc8d7c86ef3b9c3658ee4866325fc093805106620dbc81f819525ca43fc7af82bb031628d21b7c36f06ee3dac37d8e9486ef57c41b9c83d10925134770436f9a221bec6c14331a07e25fc093805106c60cc40c58f6b1d2a349c33282bb098200e436591d51ed20da61628274866301441b1897f024e0cc21b1d2e503ae4cec8804331832a0cc41ac8f6b1d2a349c1aec665057609d426080391a250d66af8883d109221144198275058a3e5c6888d832c820aecc504331866231547b5433186620d642608ee086b357c441e835909121b2c6c14359a2561b3c33282bb225e266c9ed882f0a424492198d13105531b2c896412785520d641988195024e0d841ae818b12dd0d761ae833886c35ac42fb828d33590d76af8883d109268941add44d0d7e3b921acc01d00a236148248f6d220210bcaf892e5107a3ba44248c0d058a12241ae912c855314fc131832d05520cc636186bf209608ec82242a98cce12fc00e8127067257c4422883d106621241ac8527066220bc009899b055266a435f89f486b334dca268ea686733a544918d268663149c33384bf2be220f442493cb105e0a7c00696411dc1049e02882a1024d0cb600e911a862b0ca4bc7819b05d2307c379947907061ebc1f042f1817a010c293816f0e1e2434a0c820724b90ba619491a685970ce4cb742878fca0182124c5372c3908deaa3883d2e4504be0288e56810b0a4c9ae4077897a0922016c237025e00b4042801d00ed08de84d8085805a1b6c01686c5010a04ba117d22128fe48c490c9672827b0a4c2fe97450cba51fc4678c76825f04f4856812f0d9e00b209ec12f0db600b2097d09b22ca1b44016c13d246604bc09e802d216248ec71e402d827a48ec016422980a23bb20f2c05121ed02660288eee805b02642de813d008a00b4429806b027e08bc0f2802d025e0ea434b8b9f06b10796c62812e805b04bc09e80990b7a011411b802d17a601440f286c7045107964a18287069607949919301199d08de1658051046d0b2e02890970d96425211bc6d90da6455a09ec099027a08dc73c801d293e3c448588203233d08de11b812f027a19d45dc801d01320d341658232846f026409e812f0cea2ee411b82cb003a09aa165c06b027e16f4165427ba236120c8cb426b8d8e277211bc12f027a007436381d8845364fc88042258df642ba0d2c697034904f609e90ad027a) (q (ReplayFast.packedGroup 6 0xa8a02fc05f12a50a8e1518f0e854b26ac9b18cdc854708a4140cbf90d961b3c78598df1e2109d6a2c860322f109b600e914884433bdc00e8ef483ab419400e9062837b3c3c0b4c01d1e19009625b95eb261601340de40038006009435c99f4804b00946be41278a42692a08bc19303b614dc9528ab92bca045c00d92bb0146166424e86ab0c26045208bc193085e4c2c1868c43093663da02fc37f2b4500960128117223500964bf8003004a049c028805f223605a40ea90f684132ae4af280cd04424d741c3848a83ab16c481f89d10c26082429b81d50bc2127495d86aa84130bd409c86750a7e31c4865878b0572637c3dd8ae282d33b8481f8bed1fc1049e09381171429049e02f8025024e0824b088ac902d2130423f90c9025a3f72104cac902d25844adb8209093a0a3430997b523e64e54b178a0132c1082610486cb1fcd0826260812d219505a629f8ea72c2267fc29386651da609b4748837f05721344ad1938c824f3ba4b088ac90982434c0968fea80bf596c012805f024e446c00e8ee7224e0b9c8234127942a007456499ff1ed63b9c89396111fd243940bd8a6c80bf00940938209223609d488a8ee10cea40fcd3585070e7e1224367941718f6017c0b44275a22a3b840cf8ceb09360b2c290859d0cca40fcd3581cd3496141c244886d282e47a47b442098a7e09d415184bd0502082463a826d00b62fb43718fb9205d0826151820905033ec47539a6b0a0e1224a0b8fe684131994151859d03ee082429f8ee100b653ac00889c914e629d42e2816705020df421899c28547410c7718bed1fc909d68248ee917da3faa093c025159258440938fcf1d4e3f943c582b928621484332895102ce3624468869e84db04b47694127824e12f4046812d85721a72093d0e11dc60ae4260869c804b00946c28bab0b65045e00e9118804b009408b8127014a446a093d23b00a25bd4027812d0396572c9aa8c41088e486c1284117a86248ec02896f5022e029489490492d8a1994290812721a64e2c15c919311a1049ec30819f12ce3db208bc051025a072c1544025804a112c25d93ad24765844adb849d022e28748984117aae60b64359402585424eb491d96112dea55cc88090d31fd65aa415c96c50d3900563098f5b0d61000e001897f002a391c6be8053024e0094bfc828d022e1a5c35c91190bee50045038306822f0a34ad0883d1092045c00e8ee9181e0c1a012c127004a432c0c7823b86e64f0a012c1270072009408b801d18165ac482490d306361dfc0c788311112258a08bc0512236278c87b861321964464953883d10923b846078116804b08ec00e80250a7e24f40c78aa68477434c0c78024824f014c028853f01220a8409382010b5656840c28843241a08ec34b82112eea0a34b408c0b0bee5ac4d4d8327269e4d745e886590efe62bc31285512d061394af08319075e4e2416a862c8477049cad08843241a211444c81850072014cbba823b003a302cb5890d306361dfc15b83c111125c841be8feb341244a211dd5a11086483429f84b92cb616ac911807121a644c49c582d122522974d0485d52b0105a687286cb219d049e028812702d240fc7a0823b0d7243fa11dc28d0a7e5f0497292152d5210d4098832704160dec3aa85c119821b0cd1a90e882d3049c0288169024e08ec0dcd7c1086a5a82093c051054200e4093801d05b2278c0dc88f5000e40bc8238071260e184c0d084750d62163c82141b9803a072cb7a812d8d9643f2093d1012092434c03892e5243a1e3c7f540159c8e0144001897f002a049c6bc812d1b0a1afc35c8d813362360a096cbab003a360c36786cb1b0e637c6c04127824e080429f81c3025a080417a94d0824f049c6be812d278620f4424836f013a0d6a093c1271a9635b46c28d11003a13046c189e30d3a1b3c0d08bf11a6d049e02881272192001c8808edd003a130487f89e30d3a1b3c0d08fdd22064f6c87d4127825a0094196812d278620f442489e32236184c7708c0d058a432c88c81178d9e4474ade81a1222900969e1883d109200e4244912d1dca4114867801d0982016c60690f12256531416286cf034207148e38d61224900560018015004a5dd4039809d851a6a6c45d8c0a80e70844b44402580a243dc096853f207e01c497297bb038249444f08a3a802b014400a85ab004a349c6b68d791b0a57c4038801d05b2210c05c8d83241a07149c5894d024d009600a812d00a25684421887122360b6487b85ab260e071417a8212802b014400a8025039635e2012c2d9025a01449e1883d117e009425e859d04b6596a012c1cb000e55dc87d401580a23db482483630709000e001897f004a027400a8e4f0d861afc72899651c95005604e8dcb00a2390c67a8bd5002a0ca4029801d1c9a2fb46fc8093018a5fdc0cd92e900e61da49d982750bf65a8c38d9246813b005404e8d7d2b4220f436184891092513408b409d813a361400e8d830d9e1b2c136409d802a568441e88492ff209d41628f96804b25fc0018015004a027472782111c9a661435f8e4a813b01447218071002a0804194805305b2027483882a303360a9a04ec01d00e500964bf8003002a00941089775330a5a22012c015030a16ac028832900a600946bc8d8500e2007416c80b91b06071415d809d107a210c8ed8871241a) (ReplayFast.packedGroup 6 0x1ae408c41f9af660d1207cc0f9242904664bf81fd05a20c6429f85c3140a046409c8a2d065a083a0e0c1c103f10cb629f897f06320cae90a81c505460caa08cc071242a03e40fc81192d0503e60cd81e701f10c9e36186bf1d190c66b4186b92d525f0497280712f76055490a81c5067e12fc283851709ae0c64a2c918f20123e342ce946e86335aa4be0833f0a2e135ca2c8e7482ab0cf419f80712f660244b4193b502a90a5e26b945882ab01544458517006a13c4193968c81db1ae407640f9a39e0c64b4140ed82aa14fc07680f9242a071419581491cea418c7c6845120110526b4181191882185cbd99a150292135c14b950b0a2d0cae35f8f8b1ce641842d581f382465c1a0e0c34f023211d430f88b70a790526d0a85f519ae197207cc1550a7e2d4c0e1921503da0caa069c38d0ef2034a076c15500e25ecc048853f00aa07040df92c101da2a3462096830c2e0524289850d242a082c0f9858d0b12163ca85828501f200d419685fd04fd0cb62318467093a19349d0877d29ea1eea07cc51300aa00bc2fe832701f257843ee4149ad0628142e1922d051a495457a807b15ad03b629f815503824b040df8697065a48541058335053a02440388055006a14fc96081bf2f660284076814909310cd610580712f66024429f844708ea16342c48331148628ec2d58fa881f703ecce9997513950cc62578a990142115c9f5432d8a7e4b040df832b940a312218cc055245a13c428b41c180e25ecc0e096832e8a13c4bc995150a2d070603897b32f2a0c9c144957f0539055697280712f764944be084350a7e0c640e0815509310c6634b97c10a7e2a2c09892e500e25eec9288435067e572cb548289064e0decabf8b6b0e461eec98f87bd0eaa579c3808b6c85a348cc16843078a26143414293a10cb20c2c30b923c85a31ae416842f589e253f2168c9e905a20bd49cb8f0c85eb00e425f8667059e475415b849885a31ae41688b470d7e1b0c30196a523310b460fe897f0a7e0b2a151c4af342a2a34cf485f504fa005cb19999a84df078c05980232a9e14dcb8d99d125761c0413741fd8d72065410684af227506e637d8eec832b0144cf9406f8006065403781fd05a20a8c365919703720a8c4bf90652b42210c90685ab0a7e0b2cba2894909310a8e16882a305cf12248cb42a3854614fc4bf968300e25ecc8cd9191342a67a42fa851319ae32043ee42a38ade466c24482a283fb0764037c1950396000c0378121a4660982037c003032a06e4003805116560b9c16c897f2b42210c367920d0d9601bc09091451fe2451c8388fc50931048616c9145229a451c0f68537263a1f3c2fe80b90b32127403692df08c101bead08039030a210c438920d107a22fc3678051097a148405f97ad106213943c487810cee18c4417844f089a04840e280b90046005c037846308ce126c24e86af0d5a1f0493f857d0a0e1cfc48381fd1196309447041fd82ca1ddc66f41218a4212f402891e9042608540fe858109d604841f6850b11890b9e0e581bd80a209b20dcc97f037a06e4168d2331ced06e6048803900a206dc0dc81d900e25aa4ae592152f824b94bdd82c5038a0b4480b852702a24bb415d90e1066a3e72168c039097a167429082d10d96406c33298d702f2640a168c53f0bfa5d14bd084e5202a0aecb0a41b9837201449cb915a854f12f42ce85212df507f625e859d2ead06f64bf81bc83ab04b486d41bd9d964efc03695db03960b640de81d52d7218c4cdb41d58d9601443679158837b01440e5801d193223d42449156832b000c91981d5037a065473b90d533ee14fc4bf85fd051a0764acc82cb0d9e0a9c16881db03fa467a168c4c121ce04b480542cb9f5a12747db85fd051a5664ba2846d0ed24d3c0a084710e6a4d5a153c2bb2322068487341fd8b7a14dcb0196b70b2a144c28682850f9a4e8432e81fd0cb10a8e8c89197342a67a42728a551f1d00c6874803121c10976165825c832b00740288195091246541539148832b075415186cb06ba00e402d8f3905a246342ce852104c6016c01c84a10982199415d98d723aa20f41628d890c62438c8038515032a266c0c58f8a85a3130433282bb31ae475441e82c5109253746b042a3a4660a8c152425d88de0972151c6cb05450b2ea0b861308de144c286825f0d5628343ea828527421962151c0511ce60a9c72a41bd854606f2148cf0b1dda2fe412ed8df04b9098e161921083ab48cc4bf8291037a07541658e7704c612248cd8f8f33d2465a165c4c100a2007415295a1107a0a748a48cc310925cb455242a5803a39d2148d23305460b2c8328bed0b56016c2608e770072098c14895a1030a210ca62920d038a402c7c7919100aa14dccb790e70f160b0c15242cb85461304919805112fe0b2c168800704c20a44ad08489107a1b3c424931b058a18c47b99147228a453402a95bd263a242c307849d18ad0b464bf923305460b4417386cb054e4182173c03900b613041488bed2b420614244883d298a1b3c424931b058a11bc55281c500ae11bc8c69199200e14dc3e7931d0b321274338850d27be1192168c97f05531b2c15442cb80a20b2c00382631ca90b2e26082cb2be2098c367883d10924c6c36582c520c218c4c6f906685971224154c46f0d9e39ccc6f8e78854f184c50d42a392fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc02b966a82b316940f9412faf6601c404880570d7248540f6815b0a560bd427a812f0b721b3c8cf414980ae5ecc03880912f825eecae59215067e0cf4144814908ea111c35395e7243600d4aea87e70c1905262c68ada825f12b4b2e887f0ac5042e33987010d4102ce620861101225ecc58b95d52d065aa4be0833f0b9619ca055c97f14225f7c8c3807133d2052405940198006006405582290432014414d80510d723972055c12f2f3e00e402891531dde1bec33382cf0d7e45448ea914f00ae180c14684af056e5ac4a1b8bd121b21ea416f866b332500660ac800312fe02ac0858f07041e14ac23780191e19042e0018159015625fc085852b0546466ca2c833719925582151d951272e2d1a085c0ab12fe4624260810b0d7e461214bc6bf2349042e02b82cb151a042a055c0ab31b5083e2448f0a81570a5c4bf820f0df60b9c29584ad00b6130423782bb254e20f44248c0d01560b140e286cf066e467c25585b925f21f343e983071121083e1078296803312b45469a150032562c25542979cde6544c0b41598006056413082970452014414dc6fb22950a5e0f08219aafa08320acc00312fe0564c6d8a0904321bec3659951232d08667378f07041f1bec8c4415982b20864251820f04df66ac8cd420f894612b43d5843106be39d413789c5162e17a4037820f1f1a0c3cb8390628433461c15197de82b3086425681591f5a09be8ca86bf2335097e79086bf1e350566a5c8603019e0564d1542499baa1afc6ec421980ee0864085c10b21c908662578fad2fbd0586a2a90350f520f7a085d1ab1cfe3c5401c8c1c80df0a6c8c74003800601bc6b24075a5be5972037c00300de0d3202fc16f0a4e0ae402f406f80de000c843406f800601bc03a9223003a2e7c85540f785ea59749ef84f904324faa074c0f701d24ffa07bc8e727fe03dcb4740758466058403a810b2d0667a4d0a813906ae135c90a85091459058611980712b2a0582112c18702f63ec20fccac72679064600e90ac80eb16ac811406f800648cc4bf806f03f2007471580751d9e2fbc36790b10d963b340c6c61304be1aac3e7806080eb016c260897f20465684244883d08de212405682c5154a42aa037c07500de00740c88e2b1d8e00e400e805b044a42b436590ab0c263f0c0bc818d0d9e07149fe90b0844b007411290bc832315bc14b8191007215bc02d84a1044a3f2a0c8c56f049101be037810bb0e642b203ac97f03f2007403a826f18a6064412f810a84df00749ed90b10d9e42b20c8d0bd0d9642ea03ac01d12fe09bc4f5861300ea11bc0c84297844a3b3a137c56f044a122486042499c660896367806083f301bc7158ec7044a42b2037c4af1f5a08ca001c06f000602820e0c36f1b810556aad8d40828b5e3416a826e823305e4293837a81f3350c0968d7481db21240a240a180a2362a001c0032466000c03781190396000c037811912fe03e407680a1344236aa050c0a10a7e0a8c90a81c502aa34146a38fd31a65055667d98911a7a4bb4d1840ed92fe046405097b30a7e03b41a28dc10d960b2c6de40ed814207e435c846d344d02860508dab0d7236a404e9a2e81430554076832d0a7e4b04bd98091038234146a38d770a4e098c6e080a109ca5f24b0a41c1865a14fc96097b3012212fc0e0824904220dda124cd450a4e0e0a0e0c4bf0a7e0cc4cf480a10a3e13942a588d10d7e0702076c15501da09246828d471ab636e47478d3284935ee435c84bf272e0e0a076cdab01da1ae425f97b9070503b629f84af33d203b207cc97f000601bc08c824922ee04644bf8dab02aa03e46d481fd8422354207cc53f0546055407c8cfb03fa3692124cdab02aa14fc35c829703da4c1c12482d533de034a14bc155063201c4bc986b902aa40f414b90e51a0636dc6ac8187056e1484b0a9a2909ca5d1214bc4af2f6609d20aad6a925ca48540e281552d06141c14b8d331b723b6c6a34297ad524b9490a81c502aa5a0c28384bf052e1ae41c2cdb71a8a238c6984297ad520a5cbe0415580e25eecbe096a902a90a5e19f9683052e145a1c1c53f1a0643946a2839706f7199c15b837f092252ca1bbcd49025a3ec21b4c36906e700746d4436f825a351a1b4c6cb04ba369a1b0da6f024d04664bf811906c236ac12e97fd1b510d8e16186cb034236d21b0c01d1b550d766d484990d3a34f21add55b1a890466919811886b3348c6a481811a490ce68708db70d3a350219ac8491aae36d40a2c1cd028a049a08cc97f02310cb62d58d5085a31bec68a41c99b4a15540e4411985a204620fec6bf03fa34ba168c53f059668ba08cc11905a233ec25f8d2d2be220f469e955b1ae10cae1958d1a863314fc5a981c30a7e40f462442d1823233ec35c8da91ae212bc16895810cbe0c62195d7a931e50c6625f8d2d007e34541678c1685a312bc35f82d11f5a36d2168c4af03fa3eb469741fd94aa67946d341198d7204620e0cd752ab6350a08cc1191b51051634d9642823367a4d17406f800648cc03740eda42a01c404881c080df000c03782d103fa25fc07686b9065a0b440fe897f065616ac4bf81fd05a2046419683190a7e0512195c3190a7e0cac831414580e24854bc981450376290c2c49682865b1ae40fe82d1023225fcbd980910a7e0cb4165829c865b14fcd2b83308233) (q (ReplayFast.packedGroup 6 0x46407c8d451b6e347415b878c81f3046424199a5003a086407c4119890609c402081191a8a0a8c0404119b34a00747a080f99b7a350c25f82a11b6902e600d857f0006077c05c80b304e233ea05cc01b03be000c22c897f2d1202e473897e8817316ec2958459264a12cc295927d0d2650dcbba401b811a0a4408c81df0166000c4bf801b1592112405c8daf1a7e36c425e852918c6223205cc4492f7236a43c599ff017234846a084e7097a16742a440b988b2120c07c86b901723b2c0e082b9032503e6ab884bd01f1070625e812c832734642608338817302e40e0401b85220464059800308b20b2c0c9959b03b637a455c801b01464aec53385bd09fa1eec6d18da934fe34b2165c1190166368c6d482b90553133c1ae420b841628ea152c45904e25a2214dcb2719e50a4600181df023207ea140ccfd04e236c20fdc4592d12051613880d4823348ec0ef80b30006116424181450232340401495971a0d04660468003016611dc08c814503f6007414880030166051414d41fb8082007422c844925ca0bcc0fd8d6f28b6364a0a2c119000602cc0ef808d028a0a02151c78f2b950a6e00e829b3275046600180d50166368c0468003003a64ec05984bf023234f20a2d6a902890a86294837f056e199c389429b80821124a2d8da4852336cc6048d168503035400e826f9b56302468a41f3a99e210c90688b12dee153a0f2c4b7011e2a640f695212e36544405b41df816635920eec50d0c264e12086c4b30a6206740869802835b1a9c62041a980a21afc3619158832b1e9c2df82ed32f21d54a25417b89661e9cd23956a82bf0dfc15c848c803312d40d68c452ba616ec295808f24fa248400c88e482b71b2c7454159ae5210dc1b382770b8a2a6c018405f8cca017a059c4850005005616c8071002a4c1a010c6670a4e05ec1bf9a032735006625a808f109e19bc0d695d30b76311463c89210a1a15ea001c019210e00640018021016505263658ecc80430074856834d12fe60bc25689eb282e005c010874708c643cc0ee40b38032000cca882328007006400190a6803302cc00c8d7c8167006405980a0818f01446c640bf858a62fa059d233003225fc1b4897f000600646d180bf0166056c68a40b39b5202cc68a81fd1b5502ce0598d152d520522059c0b31a2902fe00c80031b4602fc0638daa81ef47ec30182e4818f130467d89c532a2031c01f80a71b521afc25186670655031eca89a30817f006467d86fb1b5502e625e8db8816b327405640ab93ee03da019c16d038e56147aa884a8033006400192330afe444a00cc03300a243dc00c81cb015500ce00c80ab032a014400e800312fe02d40ef9149006602fc00382d900a207840d480b9038a45140ac8f72817314c425680510172008c00b815f191e0bec23140bf800e01448a280bf1fe100ce028803303da07948a1403383c2024425689f7000e014436581e5038a00cc0b3816b1e763fcc613805509ea4f0407d80c7274100ce02893c3108a20f47f8883323b600cc36790d7206e45320f2c52b254a3b120efc0190156077c00e92230539077e00c80ab12fe000c0ca80b503be079416c9307038a488c13781a90d96418401381f31f1509be91186cb20c2401c05f918c83cb488cbef41df83be1b2c04882d9260e07b40e292230072635c422883d1066476c3679007233232f481b808c83bf488c0ef40b580a200740e593bf002e02d48a88c990aa502d69df8017016a3b2c0e5805103c212b4231846509e613b493f939d265e1b2c64a40ab8156014487b80ab1dc200640ca80ab003a25fc88c89d105764a9c41e8849181a0b1431886cf31be4472055c0030032065405581e500a200748a4824180a208ee365914683cb00640018195015665440f040ab803a25fc05582811e1902ae4bf825d0156079400e829d12fe0974365805b138a41847c58bfd02fa46342da81c50d9e4bdc8cc40ab92fe02ac00e825d053908a62178240815725fc12e81e501561b2c4bf825d00a20a448fd8057095a25fc4e2846f273e118c8c68f8b0be247645868093200d02ae365825d01563ce20f2c01d230e077e3659184832b065400c41a989ea12b4298819d079a231a0cac26112fe0aa415240aba3f6015c29585bb24fa09744c4843b0af61f3c3cb984f0a1a489c9ef8897059a2e1200cc00312fe0064055977503ca446c88981950352077c01480872239077e259807100a20a84048852b0956077cbb486c3223a1e9c673956b0d26691a0efc09111e21434b4141a9832a4464108903e832b01440ca81df2201065602881df0d723d0487f412f835e10bc2dd959281570064001812f22360ccc77081951c8e02acbb79112832b391c046903f030608ea097c12f00325dd2097c97f0006006488d9113025e06540d48219810e007a0d4d779051a302cb5892ab335e2b320cac1a9032a007c0d484b30a565d24a6184ef051a50dc2fb987a832b16fc2b3843b320d04be7708e4701571bec88c40878f4e5ac200cc00300320784028914b32a2065200cc019000625fc055812f010e0a740add7b3019d042e295850d0b1222843d68562810f5ecc0488b17010e3104b4195d50c22056c085420fa0c65c1c7c6415b81225ecc58b95d51882184430b9683010e12b4289867310fe09bc2dc923d1f4504be055897f32a2) (ReplayFast.packedGroup 6 0x7ec06b97e8803700540ef80b30006006c06a82a5035e5de463580288037077c0598003003605141b9401b802a077c059800312fe006c140802101aa09c401884c11a3900c61388d4502123702010c2812d524854be080f9038a12f4b41850700420e1413886b91a0900860d38131064a57f465880fc803700540ef80b30006006ccc297e88037368c67d8d3d1a5a03cc29384e703e500560108015003612d4adc401b800664bc00d81df0166000c4bf80248037023400180b303be006c0108d51010200c4c9d845900e50206c9d86bf2f5e021c6d3407786fe071c4bc884b2b0a002c004938105590056010857f00ee005400d80b30006023467d99a51a7a0dcca6782c3108a20f46a88af71a2901de00180b30036005403b407f88b25a241688daa80ef01dc6a48d3519e6343c6bb9685038e383441e407780ee33bc6788d0519da05b41bf81c700fd01decd294cf107a212403b993b1a2a020c69e40779a1630246ad401580a2006c0ef80b30006112403b801d002a020469c8cf71b1e35bc83997b71b21020622c808124462642040c01d089202046778cf1209e33fc681852910ce199425e849681036694a67883d0906476c9118d571a8661a46da4015b25e116400a407780a2008400d81df0166000c04080770172362c0858da9042264ea085c071010205ecbd840b98166006c6a840818172020469a8cf31aee4b5c870408181ca34146a38db9334a0202072ccfb1b4a4b5c69e40b999e2356c6a48fb11aaa669425f82a080ef0144010801b03be02cc001897f1b1601dc04ecda903fa64ea03bd7b30a56024425984ab0cd61a4c90a810b2d0500860598da3000602cc0ef802112fe64bc012c37300a21164241846f0d9e3e64bba4021800664ec010800308b202e2010c97f000602cc0ef801b004200946a885ab02aa19d425b908106b2055c03b809d17f603946dc409d813a120c22c8d1b066a34bca03957082af000cc9780033276008401284b7000602cc4bf908108b25dd422c86c308de13f46d696ad0bcd05560288fbb02ae05546c986b91b2105560aa85ab089201c4bc98bb102b23704c688db90cca1e2c25e95ec82b348540e28449097e5a0c28386670d72554c6db415782aa014425b90812bd60794985801702ae364c6948d8f2a2e501a0abc0932f664854ae597951902079c0ab8159035a12aa0aac4491ab6001c03886672f2635542b688df054d00960598da30036077c059800308b225fc0288025003a05545d38d6f21ca1b3c4c898df21d105566a88cfb030e16ac00e960d108648346d482bb018f1e2cbcd8cdc804b00940468003016600c61378cfa804b006c0ef80b3006200946a48d7704224392012c00303be02cc053801b1aa20094108874c8063126405380210036077c0598003089235440c38031018e407467f99fd0efe1afcb588d00818f02cc6d580032c1a031c41e414b8a42629ca5640c7aa2e6412018d177325d00960c385ab1a0a3704b0682c30f16210c66e920d2f35008600d81df016600c40108d3f1ae60dfc6a98193004a345c26081c700fe36cc00e8db1057200cc00580090db901fe33382cf1c12212c43188793406052a012c0511b1a072c0128db30d7236c2010c0310166006c0c981df0006112403f8021003a031c0aa808d1a7a16ac02f415588b25a22063cd0b1a923ec46ac84c1310900860598d3d0006046400180b303be006c018807f0326023422480213276149c2d58449097e1afc9cd955b0cce002446895790a9a212c3bf95850d1a17dc68d40219a16356c6a48fb10982149c16786672806008203fc05103263eec012807f0396001c5958d9100be34e203fc07f018e351c35c8d44818f16ac063805f1b81031e29385ab00a212fc35c8d9106b60dfc333921510da234438981c50766085203fcd591ab63ec425f812c806302cc00d819303be000c0df8031038201fc6b98d531a7e33f46d78081990a533a03fc19300fe0074bdc845909060654040407f814e072406384491a6a3504677807f1a8d031e22480c719e633fc80e8e8906fe199c6d040c7ac1a20f48ed80c71aee61a46dc40c7897e4b5c0aa90e08063006c0df80b30326000c06380311ae6354c69f8d17038e0dfc1058a308063064c0df893f08b200c400e84b913ee0e4451d81f71a7a26a4b068843241a20f48ed88490b560074be684cf2a6e43b433b8d1c83ef33c4ce082a88063072406a960d107a21248ed8030818f006c0ef80b3000611640fb8219002a031a10cc0030166006c0fb801d0906035404080b3057600741544015802a5dd20fbc19300a207dc6b98d3f19fa36346d98041299e01c41bf8b632ef605420fbd93b097e03540edc1091a7907266788d5b1a92316c7d841c183ee0724518419580a240f40ca92231ade098c67b41958c360d8c68040818102488c6dd4193832635cc6a9816d1a7d064e11286811a91046622c993b01731ae4b444031899e35446d18d3d21da345200fd7af3275006e0ef800308b225fc00d80b90062007c0d98374803f07ec22c84b30a0214c40cb949b003d03e667f82711b6d00a622c80291b5900c600d82f90172006c0ef80b3000625fc07c8d3521c20a6c25e8529003a35dc33388c310a200c468782cf294900c622c8991032a00c207cc0b90036077c059800312fe33ec0208271334a))) (q (ReplayFast.packedGroup 6 0x1442608015017d007e533801e817f179484940b9804a02cc0018eb30c3201ac09f8471002a00b4060804b0172023c25891cb2d361814125834313ee115410b80e901d6040205cc015307902ce00a80510da6424a04ec1672a464b0200ac003321e005204cc1bd0049013e0d197f4802b0144012826d0166000c3c89509004a005404e828b0132013c12e846d0bfa5d1405c934f09ca0c6c02894d7026e3a5a027c003004a1e4400a809d0132038429f828b0d96542460180511de61b3c03584712fce3c7c759804f264e02fa070caa90215026600a80030516027436587912a12009407080992bae5f9c0888f128133000c365809d2a120264ca880511de50386a848aa91806021c789409d8006643c04e40bf8c32038204ec01500060a2c04e80b300a213043658791004a199415d80e5000e1b3cb878845107a20cc42491db21da03b409e85fd328e02fc4dc40ed992a45647f999470a2a0b1407c8f7681cb2aa407e409d8d9600540018791004a027414580e500d6575c238813f2fce3acc088804f0c32181490f86cf2352038621899470d5220ac070814681cb000c14580b300a2130436580150cca0aec076914f08da04f47ba9947007e344a04ec003321e0392027c04f01390446035847102223acc30c813f095a27148fd960f02762c34015970c82170a2ca84804b1256561c16b82d3045e04d45fc98e281fb012c145892b32d2044c16282d705a608bc09a98e31822199415d80f9807e475200ac003321e0052079c06b08e204447598619027e12b44e28b51237247ecb07813b06862c3492a833b137a19c43ea80d30b2a156c3be40158166000ca84802501e6014436580151daa3bcc5548417000d005636580510006009400a90db15521fca00ac00301661304365805101e614fc01282c3082e068400386cf15520052079c1e101db0144ca8823a81cb000c0128aa9048103863cc850d0b8503561bc97e68167000cc878120814310ec3e785bd1fb5021e1459951009624ac11482d705a62d2c09a98e280d316fc06a4025816607640288459010e01a401280a0819716948a240258006021c0348025191e0db2043c0cb0166021a06ac4ad032e14c4baf95b11e6254e43cb84ed0e7a4f7c5a740cb8166452405992331caa000ca8481b88167000c0ff802580a20094059408788b20282012c051004a021c00184592a12028205cc5fd26f1028636386b90142425a059c0252295028600186c70d7e3bc2043d397004a0764012820d246601440128eed00a2009437d8e5480eb1b1c34c4025810e0094034919b010e009403a847d00d301a40014075800651940508075010e00948d580b9052d028603a8003010e009405080b30196519483c40cb80065424a32818500d63c848d9836508e102ce0019465016601d4043802520ea02e6d2280028167000ca3280a10006542403a8087004a02cc12f81850b56000c03594d7023e1afc8d680ed039a515a059c00300ea6912050c003014239dc00180a1010e00940598e1d29521afc70d40b380ea000c05080872a12009405994a90492000c25793a70bda694c27294a9018201ac09f80e127d61afc74285212ea24c14ba1818705c22b8471f40b3800654247438dd7063e0034ae385072c2501d603a8087800601ac09f804b005a47dc3c893d5261a4f4c1a48eb328a64704cec96c2804b021c0018025348a1872012c003004a021c35c9a4533f2000c05c9a45057602ca05cc003348a02840ad40b3830a5c3c41e88430d9648348d783611e39028654a91ca813b01aca084087800601ac369867500ea478c1d44075800601ac23885131d660304025828b29ae013c2e685fd2dda187c126833d027603d4481849f2c1d013e03584710a1a04fc02596c30a76093c07a8140804b580400140219e8a39ba00fc5950b2e14cc29a8074802b45648aa93db229e07547f94003802a000c369801f0042083200fc0211b52007c01284b1004200540018fad305900960108025002a000c78684c1174a212c41f948b1ce900960108071004a27ac14e4025802a000c17595fa8043007c257801d002a000c7d6826a803f005488c801d002a046c001401b8c26505cb158516802b021c369992f002a006cb04801e80370274bf4801b004a077c00a80210182013cc97828d32da184c8f598df0cb2196cb8285fb10b90086010809d8da6021a010c4850042028200dc0870da6006a043c025090a0dca012c485004a36aa041c2eb0db6032a012c6b9010600946d44083810612140504083a47600742428dab0d8e007a040c01d231101fe00e9064805300748a540258d8e02ca00fc01b002a077c059800312fe007c0108029004900c691197e88053354400e80293276039421881a3006100864bf80030166077c00a801b003e0084012c025023101ce45f814a8043008406a8459008235440948da31d423452010c5c32fd200a462084310f524fe4b52401f803600540ef80b3000625fc00f8021004a027403f8cfa80435dbcbf4401f803600540ef80b3000611644bf801f2fd25a2423786cf1b5a637c010401f803a0354bf4993b08de35446d18041097e16acacf801f006e2104b528d2d115a176422e84e529fa4af457081da803702cc00d80a0806305843d48b592d49006e00a96110035008635c993a803700540ef80030036) (q (ReplayFast.packedGroup 6 0xc01080e92d06141c620860900ce030407086c300ca04fc02c8041342e169422480250966542404884bf0cea2ee47e190b10a621e9c255810d0cbe3d344c38845107a23fc45f882f00ea1a942bc804901da0c4a074c6c700a2000c760802681c31b1c0288003004e54240488021004a19d45dc90a92126313c62096830c22143445086c3216203560018021052600943a99a9a8183000c0139509005a1d8203ac2c50d46160c98340598d8e00540018059004f000c0608075004d03060109a4300a2001c3638ec280eb00840019933000e63b2033c00300ce01d4d2080670d8e2604001407580ea000c0339509002a2792033c025000e000cb058dd08043019c010409da026000a04cc007021e0092033c6c700ce009400e823280eb48ec01240678006542400398fb00cd01be11e88a080cf0354001402781c2001e0128003004e0144003801d3486452a013c0070043009400e801504f5001e00382030006019c0108340800f1b1c013802500ce17dc0018293049e52c40038201009201bc189836b01de1b7a037c0210699019e0108564804f38ac010c0070402000c02480a7004a00741458021004e5d8c2fb96b118164d3cacc89bf26ba56cc32e94d72eba1d54bb88bdb2b925a94182874f011a0264133947319722474c1489b0804f0084037802500060a2c00380510982007400a80750d7e019c158806b2c1a535c41e80271092476c87690072dda3aba03ac06f00420094001828b000e014400a848300ce01aca6b8027197e0c04604808c804f047c65f820100060124012801d004e0304b768bb7027501be00a94448043001c0378075004a17dcad996b100060a2cacc83ef18165d8cb05820100920084074998504c20c4c0419a9b01ea03bc04e9771167903a601296b100060a2c605960b04020124053801d25560c1404c99a302760c4cc024075804a000cb059a38800f046c003800301d2690c03a40e98242046c074802500060a2c35f90610bee5ac4d4d8c0905be5a948184121802a40fc08dc003005a643c0128003005a0a2cac3801d0e9206a206ad90f01a903e62ec98c081d3000c074802524763854012923b000600743a4828b2b0e0c9a074c02d004a48ec70a408181020092072c025003a3ef2065c025003a25ca014c05100520092037c06f000501fe03f80248107000c03580250cea2ee4023890929aa6482037c0252c16020a012c0cb00de1b1c012828f0005032e012982d00df00948568003004a01e43a680cb000603e424180e9051601242248025177200549bd8cc3232a01ac18995d7023e466c60482cf0cce43940378f8d2de20ca4484812b0bf617ac66280c7230e4f2418f900901ca463a063c32914c206d437f406f804a032c0018483232a00549bd95d7233601ac66184c100822ee44c3817d107a210442186c31092215c438919d015a01bc00480c73372036208cc19b249101be100800301962f3c012806f061e084a089c1cd062103e60658025002a000c241937b232a39d40358299266503a607c8003009203a207cc025000600b481540e98196009400a800309064dec4cf91948197009400a9118818f11cc5b98470804b03e40018bcf004a031cd2198ee818f03e40018bcf004a63ea05cc09305290166a849086804b03a426085e50006009419080590049009e7c5918d004e3a6a02cd90f000500961a680e9004a0354063805104e2001c8f086cf108a000c145884310e220ccc9e80cb139a0734a4c80b900b20b14a6b9947023e02340c1821281db047cb8340c7857603a205cc2ef017220f2012c0e901da035402882bb23c209c400384c10d9e210c906804100060a2c4548c8f139a324433291d5327e0b14ade99470c2a02340c180771fe2044c0128b2b018d044e97b857b03de07a4bc0923d30b503b6bf680d481d31b4c07480ed069a633400140ed81d21b4cc1740e58a6e0392074c0e901da000c085d431051601140478bc905fa022c8fa9861122d0406c30808c81fb139c17840f9800603e4d2180d481f300544e840ed800650c402296dd05f903ae16b82f731b903a6b7e800304c2575c50440e583360ba2070c0151dc10356028801521ed03061a5834f1402111ca2982508173212443b98a12c8102ce03582eb1152012414589f127ba638a04cc34b1995020e00a8e46804b11dc8a14015804a007400a808301d900560598003002a00b40608025003a0394070809900d6575c5288471027e3acc289861901d616ac07680b9301a0d54c1f80d52df25f9c08f80e921ca083c0e293070db61aa407c919c8173009405980b902d103e62868799085a2092076c003004a02cc05c801d1e7d03ae012801d00060054059802d20c503860598003004a007402880e12c0248cc72d40e58166000c00a802d0182009400e809901ca03ac8c340e5816602e40018015005a009400e82051e290266059809881c302cc05c8003002a00b40608025003a1a5c6eb80e50441035602595d101a902ce00180b32c020382075c06b027e012c2a940e18da6000c0598025002a575c05c8148817f07b43149a328173009400e8003017202fcaeb982d01c103a60c2840f26825c22072ceb30c3201ac238808f0962472cb4d8343049627dc92a971502b9038601280150172064205fc09901731b4c05c8003002a069401240b98172) (ReplayFast.packedGroup 6 0x18c26380450e0e00bc366940f016203b4293814a81630a4c16382b528a2212c43c88ab2a7a08e412885d9121a009a017c045014e14dc675819f093a388c058819f0d9a0ad4900814b06fa139c0c08163041600bc06681f081634ecc1498209038a21f4425887903d207bc29b8063098e199416382b525aa02c41be823902c65c3412880cd06aa17ec9a38b5e813b149c0e39a008103042c0408099039a0272085c22901ea05643329808800f056c003811a80ef1b340654007802a58240468007004a020c0bf82bf098e042c4b4865f00ee065c368819d01d1042e0128149050e37842d380e881fb00545559611021502ce05980fd00e9047eb11940681fb575c0ad80cb01bb1b3401240b38166037403a95d702b6032c08d814505765e9206ec0b300ea575c03580dd02b6032c0a2802704e211c4a6b8513339604ec3648379309e03a206ec06b027e0bac4bf80a702b6046c0a281490cca112413885b70042065c759847129ae05f45fe8619111646f4115800b0dea479cc7840b3846201d429f95d7009201ac14580b30042056c27e80cb0236051400a81810bba010c273808f01fa24349e38197115e047c2108859011a649c06e878b0572173c7078b788463009c117c57f002908b60ba8b068033582400c42298da20182113c4fd00062e5a112caa9005902ce035813f05164e54059420f8f9e083c9fe42218dea64b210dc43b05d625fc1459969272a30d466c4219895a024cad88e2f0cde077a0d3c1a72be9085e00b828d3212196a102c78b023903ae14587cf01d6081210ac531012612ac34983b68427215ca66420fa5961ac20e6c2c7039a132c29080af255a212a106c0c50126015486683292fee17c411e891304a5082e0cf8b06833b16e447295ae818f06d482e8329323613dc5e68cc50256031a05cc0c5033a011cae793930171041643f8104840b1aac2e9826927c6094a09ec49d0ce219bc9f58468826701ac23885131d664c746118b77050604ccbf341198516012cba283890bfa04f49d3865d0f9e127466b875518461664b8b9404822314dcbfb996f023265d44e140f385165f9c08880f2837b1f2418240b58e4a1722002c69705c606f45474001899a0b3c63382bb000a000405a41b782fa06da0f0c6270bb2669c2ec81e1112e093a0ffc19f011907f6abc884b2b0907ee15e8df683ef0d1418a410580ae04120f9c33d046107961a58a0083c317645b041df89e62c320edc31723610766273831c83ab136c13f416984a2517c12a410382065b7ccdb905e80e701cc35d816882db552c425407782da01da001c00318dd072600182268383000c11641bf8006086a0dec003083506e60018bd6836f000c1c041ad800618da0d4c00330f906960018c2a8343000c654419b800639a20cbc0031fe906560018ca08327000c65a4191800632920bdc0030dc105a60018d9c82c3000c82c415d8006428a0adc00322c90566001909c82af000c7314155800645ba0a5c00322d905260019160828f000c8834145800644120a1c00318d904de0018f7c826b000c7bd412980063cf2090c0031e95046e0018f78821f000c8b3410d8006367a07ac003213d03be001902081db000c7fd40e9800645a2072c003193d038e0018ca281c3000c79640d580063ff2065c00322c503060019056813b000c89c4099800644da041c00322690206001909080ff000c645407580063652039c0031ac5019e0018e2880b3000c733405180063bea01bc28b330d00a60359738804f000c8af40258006426a010c00320a100560018e60800f000c730931720a1000e00180372a1200b402c8073004e0084012801d00ce039402881b7002a0104003802918825a0c30b8507010201fc0c2960d107a22fc03a85c3232212f4290883104b61b6c2be877f233e1f0441188290ca20fe4041407580b20054033807f0042000c01b8065005202044848c410c2e1844b418007004e009400e8051036e01cc07286751772144c286950b2ace4c1c159977307fe0fe436d9a09233e402c07180752fa102060108059002a019c039802701ca009400e880d299e210c906807f1f1e139c2a8877f2d6101fe0398027010101d63a9877f0e16525c0764073802a009c012801d00b2014401b81b70006019403380210cea2ee40148c410c2e01d40658073008e2424c1a8313023e4644948900a80e700dc01080292d0601d44458067004e032c2838c410c2e016400a8041000e0bac01284b3003a3e3c8c896bf097a210ccf1887120161b6c298919f0f4e01cc0e281e7306e26140d190e680eb009400e8027005201d4846800680eb009433a8bb9006e009c00e8051036e0084620861101225a0c28680d51141005600a8025003a009c88d4073a60e609c0b24067800e000c175802d004e01fa02cc027006e009400e80030052050c73b4029804e00a201bc0270131001e0128027003a42bc0138007004a007404e40278d8e019c0608059004e000c07496830a0e01d4a8484bf30e200dc85384492c1a01cc41e40378006009ca84802101d2310430b86112d06019409f80250cea2ee400e80e10a26143401b89092ace542cbb993073102609c36190b101c61d4c38594970f2a03b629a877c806f01d400180272a120304c38806700b2009485380371e99038600180272a1242a203ac6c7004e)))) (q (q (ReplayFast.packedGroup 6 0x211441988fb030a19940ca819100ae127c24e8059011a1e2c00d86c90d0a065c07485d9018a04cc0754059893a0a2c0c896f106526974b6c85d908be076c02c8c2301d1023e0108665004e0aecb87883d024e052442288fb030a0a2c0ca8191012a19d4003811901961b24074808f328e4c7404681c3095212743c581050d0a18f457e408f8042009c15d970f107a212416291e5321e020a031c021032a06440038057095a03cc04180630792065c049808f21e6118a047c5310042001c053814917fa046c27a81068103001c035d2330029017e332811c80b3635424a8783154101160b780e0800f051400380188067418c6d4918f04b2461a00cc01d02b5001e02c8019000e09c4012802d00ea121c065861300825ad441e8849058e017cb2281c527fa0112003c0190082001c0108033004a5ad4422883d1066212416085e5058e4b54a9f84cb06fa002c39d8149015230840cb403380b20064019842500d6032c2ee8a51004206540c88041000e635c33282bb108a20f433f88fb1066476c27286850d9203a414594d72df204accb08355328e1f4404686af0f160fc424e8027297e065a019c1950322016430998df13d647ac10b401980b2006401982eb005a01d424380cb000e005402f86d101d2377c921405f85d619d411440338032001c00a802100be01d424380990196001c0d98027009a016433282c7056a1b440748ddf2e06028c0cb81670065017e02c95d700ed0066003801933fe005200cc719002a009400c8197010201d402d81910892016400380a70cca53ac0a480b100be10943e7861303ca5514ade98dd094a0b4ccb0828503ea48f43aa93530b32195c39581dc80bf0084013816f038e03a42e48351340e017c468808d1092476c0d880a909260a7c5844019800e06440d9802703320314010808100ea013433a86650032052429b95a501f61784a91922f071a0444040808e8033132cd348018811f01643098007032206cc0138199018a01d40268021282e58ac2839a6b029214dcad280fb2a4648bc37983432a0e1f72040c059000e01acaeb8bb10366009cc30808d0f160134047867528620a2c38b83710b9e0ae47078a8680fb214400c4059803a05140ad805900fa0054138802d325d01f602c99ff000d01660a28083010202cc00a89750042051400a8041003a056ca6381970a6e018c26381950322039407180070d2e0bac23c95e90172009c0c2959f298a211442182bb038a23ec44c920d2f0e65bc1be808d00b201f205cc0072a0a4b6420081c5298a02e458940b38106008403184c7003a056c0a28449000e02c40138bb1032e19940fe40b18366001a040c0210106018c263801d02b6051400380a70292020400a8041298e52641a981970586009c0b9808c813300840a481b3039a009a040c021003a056c00381b330c22ec40138ad9011a017c0cb407d8f161994342817b0bb6177c22d89010a9e148c29288bc80b3060c1df40338a4e071c0b696448037057c096401988924fc2003c01d028a056c08d8019000e01e421240198032006c053803304e200947ab80830c260162019c007003200f402d8079004204e40d4847b130e644c4228841108623ec41d887100fa09cc0198025058228a2019c613032a0644c6f865901d217640be866505761a144008e7a8033006400d8007006611ec0418613004a029c02cca51041e011636880e8806701e40128021027206a415a8a288033006417587190036001c0198015022e06440cb847b010614fc4f598df002e5b7404687bb075a1c12019c4e70a7e01e401084fd027206a45154019804e0bac38c801b0066006400a403385d61c64003805b00f200540c8802108f6644c4f598df002e03a4b30808d082654cc0cb81c7123e00ca00dc045000e016c00d8099026e04d404080588133006c022809904e202c411480f48163132c33d85e502b1006e00d811a80b33064090401b8292010c04c8045000e006c24384cb089201640a58521159203b405e8175039e50fca0d814c80371c640228007004a009c0c8807908f6644c00d98df0442170466380e90f06089a04cc149008a001c23d80b10132505c0138905004102c603c8487302a030408f814a813309e404c812302250116022811a810306e4138949902510116003822f008a08740a44045808a09c4012404580b600845fe814880870bac114400780ea051408d80070166010c022815b04e2008413882eb12fe02544c3817d107a2104421884923b6215c9068191004e000c04197ed295e0764a9891e510fa0a642ec819701d20b140e2865d2766651c3a988bb03862d3c9234043800e02cc0218045804a3cbc0414043800e0104059815b01065fb413884c700c60a640108bfd130e05f4a638149108a20f4a6281970a5623ec44c8849038a479497b82c501d209c4010817d0cca0aec021808d32321e141df831b0d0a0df42ec862a808706f4064893333960c0a017c063098e2124459887d23ca07141628f86800f02cc07e8015000e056c08d80b3005e00b4010402f8102020c0228025005e02340bf840f00860afc03184c70d9a1994a2888810296212c139878b07d621e444a86852a7e0f0c2ec907c80870094017808d02fe0114149808d057e010c16394511096215443c88ab2a7a003c11c802709ce054c486402f804a) (q (ReplayFast.packedGroup 6 0x43a022c04500e90126a67884110ae00fc27394af01f2037a022c02d05160644138815b01a2011402482eb12fe2f248f681d123ea4e64a4883030f662dba022c049004e062c045857323ea175a020c02d00e6043201ec181008900de42a88792a6a0362017c051021e017c017803702b600f4010857f042100f63308195032200f4046812f2c1206bc0a4801504e2051415d804101062714225811b1f26065c29881d702050106b048015025e05240ca97c125ca48540cb81c5122a046c192813109ea599201ed50900ea15fc00a803904e2051401e80830d6e03a421d83470902065c0658151051a227a01ed50900ea00e497280592b9500de017805f2a1202440ca819109660204adb8015006e03dc017805f01020244a8484b32b6e005401b976f084900de0108075032a064404682b70306589c4228899007a00dc212403d981617dcb58831b34361dfca1280e8806f015c4e2860328b2407c8fd806f02d100be02f950900ea043c013806300420174041803702b60844a1892332b6e572c90a814509360b140e2803d005e61840cf811b000607044328196805f07140b38021004e023426a82b9005e17841238196806f010402f80630042009ca848185006e4e5c2129985335213f4001813903822b5201bc05f2a12009c0318021021e01740418071012206540c8808d056e00dc25780570c0651647d684e50196087c0a493552afe4d740f08275222e0dac0e08ade806f0adc03a8027004256844228833028a00dc0178c5b00a6065c0f6978714ba0df411c976a80c7043c0348015247658440ad808d0572018a034c05f004e542403a810f007202040ad8271028a021c046808500d2020c22584c5090208dc065818b08da046a034c087011a09c40a280570576542403a8039032a5f0497282890646065c126823900d1021e15d950900ea00e433386b5031e032cb9186b7051a211441e80e9106638dc21d819706164b94162808305565b3c1be971b029102162908527029237d40cb408180be3d04a84807ba72e1092031c027275a065c031808d0a8a06acc30811b09fa000c1164063a75a065c09686530992018a034c1790a4e5c8c422883d106661dca9e98130105018e04196a90291017e009815b004a1aec08740138026010691d8014805f04e40e0800315b9004e012810f0d76056c9cb815b004a024408781450082004c03182b32d7e211441991fd047200bc0328049006a017c2fb8084805f043c01282b30042051402096bf108a20ccaec837d2e36065c0b58927011a28d401781b502720704514402f804a00840cb816b012a0acc0a280412d7e2114419810f124e023451a82c914ee47f411c802f037607e4b6c4063804a004c010814502b6043c0a4803700c6017c02480410bee0a4c15996bf108a20cc8fe823904a1018e0128145021e01d403180cb090257ec041406380ea13240108041089217dc15996bf291a211442085291066215c0cb95d923fa0df40079505023604e40e0817d316a28ba01bc149028a088c0134013828a056c012810f005a01d40098149006e1324020844905665afca4688450a5220cc0cb99ed2bb100de0a28449021e056c0098149099200b403a8025004e1484a464013828a0104012810f03c600dc39c9779011a4aec1648151002500de0878025005a01d401b805f8d82032a01bc1450082025412282c905665afc4418845108220cc42b95d923fa0df4007802f032e566c6f58003023602340df80d901be01ec17f402f828a17dc0138c5b011a5a94015c6c501d1006e0038018802762f40cb40078102004c33a80070322065401740138cca020415d802b006e006c03a8027254e211441e88fb0026052403180cb00be1b243bf898901d1018e4248027000e0bac44780570bfa0a3412e80830896131c43e91e5105e0714162851f0a4e5d1432e8465032e0754ca7849d2b3605940a090b280270aec9538845106623ec41e80e501c6199400382eb111e5b3c041825d0196017c10287810f12004a015c037000e0bac447801b00ae02040c880750576199402d92a7108a20f447d884923b6018c0a485bb2a7614ac10c82350236065c0b884ed17ba4c3c0158097038a48943ea93df04a9018e42480750322001c8fd84ad177659b40e28197012614c4b0280cd2ad265440e44037803602040038225321e032c041803700c6052405086c901d1018e00380270cca0aec11280cb0cea5b3c364883d01d24f9c10d811a806f0894065819105160bac4478087006e023408d86c9007e03a403493e900b31e3c0cb4013909200e402d93cd09422eec009844f089a074c37682ac8037020433a80070322065400d802f804a3d5c04186d101d2063403b401b81020aec010800700ae006c03a805b254e20f442494cb029201640138063019617f4017846480c70aec953884511f61994364805f040a03a43bf808d0f9e65a44f79253319d00be24e849b10920654003825d0106479405a802e80b302040038057138a12b401081950322046c09c81c102fa289449d89ed08c5006e3328081057600840ca8191000e015c0318027030a5c3c422883d11f620cc8ed81270292023c3f98059013202343c5801b0d0a065c2ec813d104d026614581950322001c10696d9032e00ac1e480ab0105016606582bb2e1e210c906883d23b6) (ReplayFast.packedGroup 6 0x4e00a8009004e007401781ed012a004c00d92150391006e03c800302c2030436680ee8027002401781ed016e14dc95288390026006c00487552a9e543a009c009004e00bc0f680b70a6e02fc00e9791028a488c08a9a0b02ca00dc16d82dd254a20e4019885f0b92209438a87c9087a0d9c00981c325be015407f4037879e51ca019c02f0f9e006a017c009000207b499d402d81220022015d9b7061900a606981eb07fe02da013c009000255dc00d959500da01c40f18ec9260216f4ac1401f802a009c0bc8196803703a400c86d10049004600d80108027090c132400d80f204e2001c0750012024401480130056000400e8bcf035a05140178003032200b2001c11b004e00740068201036e000c421920d108a20cc014802f09ca056cbd682c1005209f40a099d90012019411f801d179e051402581ad029214dc0f680bf347e135c1a182c509fe1cd400f402f805213940c88037004e046c0cb95f10a4e114401f802e8007002401995f1000500de004801d179e051400681ad012200a4879811b003205240cb82c1342500b60ef84ad0cde38ba015c0750012542402f8075001200745e7806b0289007e33282ab2a820df411c9807307e094a009c075001200ac0468013000200745e781450dca0052009c075001254240098001003a006e159801a802701d40049509002600dc2cd8075001200a427295090056023427a8001004e009456c8019030a5c3c36896d7108a210c0748197106648343e785270a9e1dfc00496d7032e019401484f5000260340c88019004e13e42788091008e227401680bb01ce030c5c1983f038a5f9c00f4037800201d400480650122011c44e802909ca5424015808d003a2f3c0a284f509e213e401b980d2dae00ec9978329007a05640aa804509560e240204045805213d40048065008e117c022808901e213ea022c0092a12056414980418d9a052a01ec029001200745e7814509f201940488047113a13c427284f500764cbcc0681852e1e5a7c42288430a3e149c419920d095603542a8845f0efe00b4061983f03a900ee0d081a50a4e5a7a01bc07500521394004801d179e051427a8027043e0522015c02b00e900d6bd9807e805700ac0048065072a56fc002800d00ee056a015c02b001100ce04f970f007e04d2009c145179e00740094031806264ba017d6171082081c109402db15e00d438582391c4a0cba014c009005200ae000801d179e0512014c02934c6032a014d45902b60024a8480dc8023019c15a819a801f1b340ad4001800200ba006c0092a120092005d54f00130004028400790d2219c4198843134a57ca002c001003a00ba001c2eb2f2205540a382c12466055a000c001000615fc01340038006000600080148007000c91d815a8007011426680032c22023409680031592065a001c021000a000c0038045099a00f4004800b0a4e02f40e3814d10ce21349dd80748017000c0cb40098006001402284cd2c1648cc0ad8661001202740cb400988920512002c0070235000e004808d0042061c0038045099a14fc919811b028a13f400182cf0cce112400280752c16056c15c8a7e80130024010400580b602b442592db00090026003819f08422b2c29f811b028a04e40e084fd0302139c56a40078202001c0c38020800f0084004878b072a257c0228007032d0026005815a800f002400684cd000e0022005c04d2a92582c9f7808d2102059c03a802100b6011426682cf015a212c43198ff032d00262938661099a07f447c800910d6662a003c0112945001601d812310f2215406d80d9006e02ec00782af06fa0e7c0ff81628003002c00080750072001408d802b008a001c0cb944d109620fc632802729720514604802d2fd1001e0008007000a046cacd802100ea06440ca802b008a5134425883f2b42009c259821480030114014814500024e5c0ad40298052002c002811b000230240ad802db30a0232014d7ed0cce002c17588a9000a046c0c8828b005200840008c0902b60234b7885ef018e009c0fb93c9032d006e15d815c801701141018024800f01d40228057272e05140228203008a002c00d8007005a429a00dc2032151002e00380450016006c01984871812463406b90e08067460c26681092009006e003844900b6011400d802d34da400a00dc00b000e011400d802d899a199c03e944c8037121c604918501ae437a005c00b04e2056a005c045000e000401940078292011410180050236029c003808d001600849518173032d002e0c8802504e20c040ad400798120112002c007004200b40a28987107a212400d810f099a05f406880a70016009c27e8003000a51341678075015a002414580488017001c010802d028a261c41e8849108a20cc00d810f099a30241678667011a02b4057800b038a071c157819706fa013a016d3970057056c00d8001021d001e022800700b206440ca80450082001c02d803f00c600949018b191096056c41f802d011a06bc2b3802a80c7064403180450002033c0ad406380820344031806f00d20092037c203008901a60a282711ce2056a031c045000e016601395892be10106022804100af00040ad40458036043a020c00700f201ea016c18903f5001e03a802d000e011448d8144800f011400386970082056c0a280750ae25faa003c15b000e))) (q (q (ReplayFast.packedGroup 4 0x6e000800900360bac4bf85b2805f3b14004402b801200b40159509039100b600481cb000100ae004802b05d625fc76580008057000400482eb12fe0b64318802b006e00742988033005e00b401886b10d5e1854338803d008200ec0f59389007e10a44fe4041801200f416c8033006e14c4017802d006262ec01fc5c7172a03a201ec00905b200cc01b8531005e00b401886af0ce21274358801d0e4619443db81a30be60c12018c7df207200ea016c00905b200cc01780370c62171c016853105d625fc970803080775f2c0044037805e0004004803b006e00cc13b85c505d625fc00e82d90c6200ac1ce803d0d621abc30a849d007e0cec21483670f7602340698bc6807f002401982eb12fe4e241aa841d07ee5f4c49b403d805a007401983fd07ce12e4310800880770024175897f014a000201bc00900360bac4bf800105b200ac99d81eb277900ce00482eb12fe000416c86312b520c22018c009028a5424018402b80120cfc1a581e7170d00a60048f250055006e004803500ba255c0c9401980320002009c027037600bc00793e10011003e004801d005e5e440a2800f095a5c6c80781a30051003e0048027005e0074bc881450a6e07b405f80130962003c9118115341605940cf80d306964b7cb4d400f819600bc00e800f0049) (ReplayFast.packedGroup 3 0x3a409e802b00164c7400482c50046095cc129540800f00740034033804e00c60008019002e0074021402d80020074008c01b0289001e00380108057001c1434029800e0182004c1250011009691180088047543c004401b8012001cbc84017804a001e003801b004e0522003c00900520064a848075007200ac2948007002e112c261802102d608da00bc02d0105001e0008009005614a4175897f005200649df933b0046005c0e282bb000e245404681910236692409881a6805700ac0cb400782ee0dfc003814e80530024175897f2a1201d400a801b246600a401a847b028500a600481f31e4a512419f84350051)) (q (ReplayFast.packedGroup 2 0x9c00e8028802b00643688016802300140088001032a0644017400b8032002c36680168017032c00d92e7028900260d48007800e020c00480250001002600b80cb0d9a0062003c02d246600540008017006600840018039012a001c04d88451066007400d8145090200740298019032a064406586d10bfa) (ReplayFast.packedGroup 1 0x2800b00220054001800704020004004800d0062004c007801f1449005600a80210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40306 : (runProg 6 (evenMask 217) (s40306,get4 s40306 0) p40306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h82 h85 h86 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3278 56),(R Z7376 u104 104),(R u1 Z3 1)⟩,⟨Z777,Z4544,Z777,Z777⟩,⟨(R u91 Z1591 91),Z6154,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2585 82),Z6926,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨Z181,Z3545,Z7640,Z181⟩,⟨(R u82 Z1019 82),(R (R (R Z4806 u8 8) u72 72) u86 86),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u36 Z1828 36),Z6558,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u56 Z2768 56),Z7025,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z510,Z3828,Z7739,Z510⟩,⟨Z1232,(R Z5089 u86 86),Z1232,Z1232⟩,⟨(R Z2167 u108 108),Z6727,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7149 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z684,(R (R Z4048 u8 8) u72 72),(R Z7817 u104 104),Z684⟩,⟨Z1470,(R Z5493 u86 86),Z1470,Z1470⟩,⟨Z2406,Z6844,Z2406,Z2406⟩,⟨Z3166,(R Z7269 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3309,(R Z7426 u104 104),(R u65 Z24 65)⟩,⟨Z810,Z4728,Z810,Z810⟩,⟨Z1636,Z6254,Z1636,Z1636⟩,⟨Z2644,Z6945,Z2644,Z2644⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3616,(R Z7663 u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨(R u21 Z1046 21),(R (R Z4840 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1898 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2814 56),Z7052,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨Z570,Z3873,Z7756,Z570⟩,⟨(R Z1331 u18 18),Z5127,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u37 Z2278 37),Z6748,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),Z7170,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,Z4146,Z7834,Z706⟩,⟨Z1506,Z5962,Z1506,Z1506⟩,⟨Z2439,(R Z6862 u104 104),Z2439,Z2439⟩,⟨Z3195,Z7288,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7447,(R u1 Z42 1)⟩,⟨(R u82 Z913 82),(R (R Z4760 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1655,(R (R Z6322 u44 44) u108 108),Z1655,Z1655⟩,⟨Z2662,Z6990,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z424 1),Z3668,Z7682,(R u1 Z424 1)⟩,⟨Z1111,(R (R Z4886 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1962 37),(R (R Z6642 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2866 56),Z7108,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3979 u8 8) u72 72),(R Z7775 u104 104),(R Z617 u108 108)⟩,⟨(R u91 Z1382 91),Z5176,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z6774,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7196,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z722,Z4202,Z722,Z722⟩,⟨Z1525,Z6026,Z1525,Z1525⟩,⟨(R (R Z2482 u104 104) u108 108),Z6881,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3211,(R Z7335 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R (R Z7470 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),(R (R Z4778 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1759 u100 100),Z6510,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 Z2703 37),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z485,Z3756,(R (R Z7713 u44 44) u108 108),Z485⟩,⟨(R Z1196 u85 85),(R Z4963 u86 86),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2109 121),Z6688,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2884 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z668,(R (R Z4006 u8 8) u72 72),(R (R (R Z7798 u44 44) u104 104) u108 108),Z668⟩,⟨(R u27 Z1401 27),Z5403,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z6820,Z2374,Z2374⟩,⟨Z3105,(R Z7249 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z758,(R Z4368 u86 86),Z758,Z758⟩,⟨(R Z1551 u86 86),Z6078,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2563 u18 18),Z6906,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3262,(R (R Z7355 u44 44) u108 108),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3282 56),(R (R Z7380 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z787,Z4642,Z787,Z787⟩,⟨(R u91 Z1598 91),Z6170,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6930,Z2594,Z2594⟩⟩,⟨⟨(R Z191 u100 100),Z3570,Z7647,(R Z191 u100 100)⟩,⟨(R u82 Z1026 82),(R (R (R Z4812 u8 8) u72 72) u86 86),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u36 Z1837 36),(R Z6570 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2796,Z7029,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R Z7743 u104 104),(R u27 Z531 27)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5095 u86 86),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2193 u44 44),Z6732,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2944 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z688,Z4078,(R (R Z7821 u44 44) u108 108),Z688⟩,⟨Z1489,Z5675,Z1489,Z1489⟩,⟨Z2415,(R Z6848 u104 104),Z2415,Z2415⟩,⟨Z3175,(R (R Z7273 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3314 u120 120),Z7430,(R u65 Z28 65)⟩,⟨Z819,(R (R (R Z4736 u8 8) u72 72) u86 86),Z819,Z819⟩,⟨Z1643,(R Z6262 u104 104),Z1643,Z1643⟩,⟨(R u56 Z2648 56),(R Z6974 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3632,(R (R Z7668 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4846 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R Z6608 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z7059,Z2850,Z2850⟩⟩,⟨⟨Z592,Z3877,Z7761,Z592⟩,⟨(R u82 Z1350 82),Z5135,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2291 37),Z6755,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7178,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z710,Z4162,Z7839,Z710⟩,⟨Z1510,Z5990,Z1510,Z1510⟩,⟨Z2449,(R (R Z6866 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3199,Z7296,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3382,Z7451,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z925 82),(R (R Z4765 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6456,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u36 Z2666 36) 56),Z6995,(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3716,Z7688,(R u65 Z443 65)⟩,⟨(R u21 Z1152 21),(R (R Z4891 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1972 37),(R (R Z6648 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2870 56),Z7112,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z631,(R (R Z3984 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),Z631⟩,⟨(R u91 Z1387 91),Z5184,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z6782,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3073 u44 44),Z7228,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z728,Z4227,Z728,Z728⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨(R (R Z2487 u104 104) u108 108),Z6890,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3236,Z7339,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3447,Z7474,(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4784 u8 8) u72 72) u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,Z6536,Z1763,Z1763⟩,⟨(R u101 Z2729 101),(R Z7013 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z491,Z3763,(R (R Z7717 u44 44) u108 108),Z491⟩,⟨(R Z1200 u85 85),Z5066,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2140 u44 44),Z6700,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2923 57),Z7135,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z672,(R (R Z4020 u8 8) u72 72),(R (R (R Z7802 u44 44) u104 104) u108 108),Z672⟩,⟨(R u91 Z1422 91),(R Z5432 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,Z6825,Z2379,Z2379⟩,⟨(R u57 Z3123 57),Z7253,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z763,Z4468,Z763,Z763⟩,⟨(R u27 Z1558 27),Z6088,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2570,(R (R Z6910 u44 44) u108 108),Z2570,Z2570⟩,⟨(R u56 Z3266 56),Z7359,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3293,Z7384,(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4672,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1621,Z6200,Z1621,Z1621⟩,⟨Z2623,Z6936,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3591,(R Z7652 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1030 82),(R (R Z4819 u8 8) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1882 37),Z6578,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7037,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3859,(R Z7747 u104 104),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5101 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z6738,Z2211,Z2211⟩,⟨(R u57 Z2948 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z698,Z4122,(R (R Z7825 u44 44) u108 108),Z698⟩,⟨(R Z1498 u85 85),Z5737,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2429 u103 103),Z6853,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3181,(R (R Z7277 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R (R Z7437 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z826,(R (R Z4751 u8 8) u72 72),Z826,Z826⟩,⟨Z1647,Z6270,Z1647,Z1647⟩,⟨(R u56 Z2654 56),Z6978,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z326 u5 5),Z3641,(R (R Z7672 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u21 Z1097 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1938 101),(R Z6618 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7066,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z603,Z3882,Z7766,Z603⟩,⟨Z1356,Z5146,Z1356,Z1356⟩,⟨(R u101 Z2311 101),Z6761,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),Z7182,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z714,Z4178,Z7845,Z714⟩,⟨Z1514,(R Z6000 u104 104),Z1514,Z1514⟩,⟨(R Z2456 u44 44),Z6871,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3203,(R (R Z7300 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u65 Z68 65)⟩,⟨(R (R u82 Z932 82) u86 86),(R (R (R Z4769 u8 8) u72 72) u86 86),(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6472,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2682,Z7000,Z2682,Z2682⟩⟩,⟨⟨Z459,Z3742,Z7694,Z459⟩,⟨Z1180,(R (R Z4902 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u56 Z2019 56),Z6658,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2874 56),Z7116,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z643 u5 5),(R (R (R Z3991 u8 8) u72 72) u86 86),Z7784,(R Z643 u5 5)⟩,⟨(R u91 Z1391 91),Z5199,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R (R Z6786 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3077 u44 44),Z7234,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z742,Z4292,Z742,Z742⟩,⟨Z1538,Z6060,Z1538,Z1538⟩,⟨(R u121 Z2525 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3246,Z7344,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,Z7478,(R u65 Z127 65)⟩,⟨Z985,(R (R Z4794 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6544 u44 44) u108 108),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u101 Z2740 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z498,Z3783,Z7727,Z498⟩,⟨(R u56 Z1205 56),Z5076,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2152,Z6716,Z2152,Z2152⟩,⟨(R u121 Z2931 121),Z7140,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z676,(R (R Z4026 u8 8) u72 72),(R Z7806 u104 104),Z676⟩,⟨(R u91 Z1426 91),(R Z5457 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z6832 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R Z7257 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,Z4502,Z768,Z768⟩,⟨(R u27 Z1566 27),Z6130,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2577 82),Z6916,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3270,(R (R Z7363 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3300,Z7392,(R u65 Z20 65)⟩,⟨Z804,Z4704,Z804,Z804⟩,⟨Z1630,Z6210,Z1630,Z1630⟩,⟨Z2632,Z6941,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3603,Z7658,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1034,(R (R Z4827 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1890 101),Z6592,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2808 56),(R Z7045 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3863,(R (R Z7751 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5113,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z6743,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z7165,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z702,(R Z4130 u86 86),(R (R Z7829 u44 44) u108 108),Z702⟩,⟨Z1502,Z5850,Z1502,Z1502⟩,⟨(R Z2434 u103 103),(R Z6858 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3188,Z7281,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z7441,(R u1 Z36 1)⟩,⟨Z830,(R (R Z4755 u8 8) u72 72),Z830,Z830⟩,⟨Z1651,Z6282,Z1651,Z1651⟩,⟨(R u56 Z2658 56),Z6983,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3661,Z7677,(R Z352 u103 103)⟩,⟨(R u21 Z1104 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1957 u104 104),(R (R Z6633 u44 44) u108 108),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2862 56),(R Z7074 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3895 u8 8) u72 72),(R Z7771 u104 104),(R Z613 u108 108)⟩,⟨(R u91 Z1378 91),Z5165,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6770,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7192,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z718,Z4186,Z718,Z718⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨Z2464,Z6876,Z2464,Z2464⟩,⟨Z3207,Z7304,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7465 u104 104),Z88⟩,⟨Z936,(R (R Z4773 u8 8) u72 72),Z936,Z936⟩,⟨Z1712,Z6496,Z1712,Z1712⟩,⟨(R (R Z2696 u100 100) u120 120),Z7004,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z481,Z3747,Z7699,Z481⟩,⟨Z1184,Z4915,Z1184,Z1184⟩,⟨(R u121 Z2096 121),Z6674,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2878 56),Z7122,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z650,(R (R Z3998 u8 8) u72 72),Z7793,Z650⟩,⟨(R u27 Z1396 27),Z5261,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2366,Z6790,Z2366,Z2366⟩,⟨Z3100,Z7242,Z3100,Z3100⟩⟩,⟨⟨Z753,(R Z4342 u86 86),Z753,Z753⟩,⟨(R Z1547 u86 86),(R Z6072 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2541,Z6899,Z2541,Z2541⟩,⟨Z3257,Z7350,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3519,Z7486,Z141⟩,⟨(R Z1013 u18 18),(R (R (R Z4800 u8 8) u72 72) u86 86),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u36 Z1821 36),Z6552,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u56 Z2757 56),(R (R Z7021 u44 44) u108 108),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨Z506,Z3811,Z7735,Z506⟩,⟨(R u56 Z1214 56),Z5083,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2163,(R Z6723 u104 104),Z2163,Z2163⟩,⟨(R u121 Z2935 121),Z7144,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z680,(R (R Z4040 u8 8) u72 72),(R Z7812 u104 104),Z680⟩,⟨(R u91 Z1430 91),(R Z5479 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,Z6839,Z2398,Z2398⟩,⟨(R u121 Z3149 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z773,Z4526,Z773,Z773⟩,⟨(R u91 Z1584 91),(R (R Z6144 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,Z6922,Z2581,Z2581⟩,⟨Z3274,(R Z7372 u104 104),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3279 56),(R (R Z7377 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z780,Z4546,Z780,Z780⟩,⟨(R u91 Z1592 91),Z6156,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2586 82),Z6927,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z188 u72 72),Z3546,Z7643,(R Z188 u72 72)⟩,⟨Z1021,(R (R (R Z4807 u8 8) u72 72) u86 86),Z1021,Z1021⟩,⟨(R u36 Z1830 36),Z6564,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2771,Z7026,Z2771,Z2771⟩⟩,⟨⟨Z511,Z3829,Z7740,Z511⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5090 u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2168,Z6728,Z2168,Z2168⟩,⟨(R u121 Z2941 121),(R Z7150 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z685,Z4050,(R (R Z7818 u44 44) u108 108),Z685⟩,⟨Z1476,Z5587,Z1476,Z1476⟩,⟨Z2407,Z6845,Z2407,Z2407⟩,⟨Z3172,(R Z7270 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3311 u120 120),(R (R Z7427 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z813,Z4730,Z813,Z813⟩,⟨Z1640,Z6256,Z1640,Z1640⟩,⟨Z2645,Z6971,Z2645,Z2645⟩⟩,⟨⟨(R Z295 u72 72),Z3618,(R Z7664 u104 104),(R Z295 u72 72)⟩,⟨(R u21 Z1051 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1899 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2815 56),Z7053,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z576,Z3874,Z7757,Z576⟩,⟨(R u82 Z1344 82),Z5129,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2281 37),Z6749,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2973 121),Z7172,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4154,Z7836,Z707⟩,⟨Z1507,Z5966,Z1507,Z1507⟩,⟨Z2443,(R (R Z6863 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3196,Z7289,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,Z7448,(R u1 Z44 1)⟩,⟨(R u82 Z918 82),(R (R Z4761 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1656,(R (R Z6324 u44 44) u108 108),Z1656,Z1656⟩,⟨(R u36 Z2663 36),Z6992,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3670,Z7683,(R u65 Z434 65)⟩,⟨Z1115,(R (R Z4887 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R Z6644 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2867 56),Z7109,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z618,(R (R Z3980 u8 8) u72 72),(R (R Z7776 u44 44) u108 108),Z618⟩,⟨(R u91 Z1383 91),Z5177,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z6775,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7198,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z723,Z4206,Z723,Z723⟩,⟨Z1526,Z6030,Z1526,Z1526⟩,⟨(R (R Z2483 u104 104) u108 108),Z6883,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3219,(R (R Z7336 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R (R Z7471 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),(R (R Z4781 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1760 u100 100),Z6512,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2708 37),(R Z7010 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z486,Z3757,(R (R Z7714 u44 44) u108 108),Z486⟩,⟨(R Z1197 u85 85),(R Z4964 u86 86),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,Z6692,Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z7132,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z669,(R (R Z4008 u8 8) u72 72),(R (R (R Z7799 u44 44) u104 104) u108 108),Z669⟩,⟨(R u27 Z1403 27),Z5405,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,(R Z6821 u104 104),Z2376,Z2376⟩,⟨(R u57 Z3106 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨(R Z1552 u86 86),Z6080,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2564 u18 18),Z6907,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3263,Z7356,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R (R Z7381 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z789,Z4662,Z789,Z789⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨Z2600,Z6931,Z2600,Z2600⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3572,Z7648,(R (R Z192 u72 72) u100 100)⟩,⟨(R u82 Z1027 82),(R (R Z4814 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6572 u104 104),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2800 u120 120),Z7032,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R Z7744 u104 104),(R u91 Z541 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5096 u86 86),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2194 u44 44),Z6733,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z689,Z4094,(R (R Z7822 u44 44) u108 108),Z689⟩,⟨(R Z1494 u85 85),Z5677,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,(R (R Z6849 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3178,(R (R Z7274 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3315 u120 120),Z7431,(R u65 Z29 65)⟩,⟨Z822,(R (R Z4742 u8 8) u72 72),Z822,Z822⟩,⟨Z1644,(R Z6264 u104 104),Z1644,Z1644⟩,⟨Z2651,(R (R Z6975 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3633,(R (R Z7669 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6610 u104 104),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7060 u104 104),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z593,Z3879,Z7763,Z593⟩,⟨(R u82 Z1351 82),Z5136,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2304 101),(R Z6756 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),Z7179,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4163,Z7840,Z711⟩,⟨Z1511,Z5992,Z1511,Z1511⟩,⟨Z2450,(R (R Z6867 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3200,Z7297,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,Z7452,(R u65 Z65 65)⟩,⟨(R u82 Z929 82),(R (R Z4766 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6464 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2667 36),Z6997,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,(R (R Z7690 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1158,(R (R Z4892 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R (R Z6649 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2871 56),Z7113,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3986 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R u91 Z1388 91),Z5190,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),Z6783,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3074,(R Z7230 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z729,Z4242,Z729,Z729⟩,⟨Z1532,Z6054,Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z6891,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3239,Z7340,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3449,Z7475,(R u65 Z118 65)⟩,⟨(R u91 Z979 91),(R (R Z4785 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,(R Z6538 u104 104),Z1765,Z1765⟩,⟨(R u101 Z2732 101),(R Z7014 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z492,Z3776,Z7719,Z492⟩,⟨Z1201,Z5072,Z1201,Z1201⟩,⟨(R Z2141 u44 44),Z6710,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2924 57),Z7136,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z673,(R (R Z4022 u8 8) u72 72),(R Z7803 u104 104),Z673⟩,⟨(R u91 Z1423 91),(R Z5441 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z6827,Z2380,Z2380⟩,⟨(R u121 Z3132 121),Z7254,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z764,Z4470,Z764,Z764⟩,⟨(R u27 Z1559 27),Z6092,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2571 82),Z6911,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3267,Z7360,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3294,Z7385,(R u1 Z17 1)⟩,⟨(R Z799 u8 8),Z4676,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1622,(R Z6202 u104 104),Z1622,Z1622⟩,⟨Z2626,(R Z6938 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3596,(R (R Z7653 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1031 82),(R (R Z4823 u8 8) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1883 37),Z6582,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2804 u86 86),Z7042,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R (R Z7748 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5103,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,(R Z6740 u104 104),Z2214,Z2214⟩,⟨(R u57 Z2949 57),Z7159,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z699,Z4124,(R (R Z7826 u44 44) u108 108),Z699⟩,⟨(R Z1499 u85 85),Z5750,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2430 u103 103),Z6854,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3182,Z7278,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3326,Z7438,(R u65 Z33 65)⟩,⟨(R Z827 u72 72),(R (R Z4752 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1648,Z6272,Z1648,Z1648⟩,⟨(R u36 Z2655 36),Z6979,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,Z7673,(R (R Z348 u72 72) u103 103)⟩,⟨(R u21 Z1098 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1939 101),(R Z6622 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2858 u103 103),Z7070,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z605,Z3883,Z7768,Z605⟩,⟨(R u27 Z1363 27),Z5147,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z6762,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),Z7187,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z715,Z4180,Z7846,Z715⟩,⟨Z1515,(R (R Z6002 u44 44) u108 108),Z1515,Z1515⟩,⟨(R Z2458 u44 44),Z6872,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3204,Z7301,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3412,(R Z7462 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z933 82),(R (R Z4770 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6476,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2688,(R Z7001 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z471,Z3743,Z7695,Z471⟩,⟨Z1181,(R (R Z4903 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u56 (R u36 Z2028 36) 56),Z6660,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,⟨(R u56 Z2875 56),Z7118,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z644 u5 5),(R (R (R Z3992 u8 8) u72 72) u86 86),Z7785,(R Z644 u5 5)⟩,⟨(R u91 Z1392 91),(R Z5214 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z6787,Z2356,Z2356⟩,⟨Z3089,Z7236,Z3089,Z3089⟩⟩,⟨⟨Z744,Z4304,Z744,Z744⟩,⟨Z1539,Z6062,Z1539,Z1539⟩,⟨(R u121 Z2529 121),Z6895,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,(R (R Z7346 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3475,Z7482,(R u65 Z129 65)⟩,⟨Z989,(R (R Z4796 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1814 u100 100) u103 103),Z6546,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2748 u85 85),(R (R Z7018 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z499,Z3784,Z7728,Z499⟩,⟨(R u56 Z1208 56),Z5077,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2160,Z6720,Z2160,Z2160⟩,⟨(R u121 Z2932 121),Z7141,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z677,(R (R Z4028 u8 8) u72 72),(R Z7807 u104 104),Z677⟩,⟨(R u91 Z1427 91),(R Z5462 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z6833,Z2389,Z2389⟩,⟨(R u121 Z3142 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,Z4504,Z770,Z770⟩,⟨(R u27 Z1571 27),(R Z6138 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,Z6917,Z2578,Z2578⟩,⟨Z3271,Z7366,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,Z7393,(R u65 Z21 65)⟩,⟨Z806,Z4708,Z806,Z806⟩,⟨Z1631,Z6214,Z1631,Z1631⟩,⟨Z2639,Z6942,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3613,(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1035,(R (R Z4831 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1891 101),Z6596,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2810 56),(R (R Z7046 u44 44) u108 108),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R (R Z7752 u44 44) u108 108),(R u91 Z558 91)⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z6744,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7167,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z703,(R Z4131 u86 86),(R (R Z7830 u44 44) u108 108),Z703⟩,⟨Z1503,Z5851,Z1503,Z1503⟩,⟨Z2435,(R Z6859 u104 104),Z2435,Z2435⟩,⟨Z3192,Z7282,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,Z7442,(R u1 Z37 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4756 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1652,Z6304,Z1652,Z1652⟩,⟨(R u56 (R u36 Z2659 36) 56),(R (R Z6985 u44 44) u108 108),(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩⟩,⟨⟨Z406,Z3663,Z7678,Z406⟩,⟨(R u21 Z1105 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1959 37),(R (R Z6636 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2863 56),(R (R Z7075 u44 44) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3974 u8 8) u72 72),(R Z7772 u104 104),(R Z614 u108 108)⟩,⟨(R u91 Z1379 91),Z5171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R Z6771 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7193,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z719,Z4188,Z719,Z719⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨Z2465,Z6878,Z2465,Z2465⟩,⟨Z3208,Z7305,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7467 u104 104),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),(R (R Z4775 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1726 36),Z6498,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7006,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z482,Z3749,Z7701,Z482⟩,⟨Z1193,Z4920,Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z6678,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2879 56),Z7124,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z656,(R (R Z4000 u8 8) u72 72),Z7794,Z656⟩,⟨(R u27 Z1398 27),Z5282,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6791,Z2367,Z2367⟩,⟨(R Z3101 u108 108),Z7244,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z754,(R Z4358 u86 86),Z754,Z754⟩,⟨(R Z1548 u86 86),(R (R Z6073 u44 44) u108 108),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2547,Z6901,Z2547,Z2547⟩,⟨Z3258,Z7351,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3522,(R (R Z7636 u44 44) u108 108),(R u36 Z161 36)⟩,⟨(R Z1015 u18 18),(R (R (R Z4801 u8 8) u72 72) u86 86),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u36 Z1822 36),Z6553,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2758,Z7022,Z2758,Z2758⟩⟩,⟨⟨Z507,Z3816,Z7736,Z507⟩,⟨(R u56 Z1216 56),Z5085,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2164 u108 108),(R (R Z6724 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2937 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z681,(R (R Z4042 u8 8) u72 72),(R Z7813 u104 104),Z681⟩,⟨Z1446,(R Z5481 u86 86),Z1446,Z1446⟩,⟨Z2401,(R Z6840 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3150 121),(R Z7266 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z774,Z4527,Z774,Z774⟩,⟨(R u91 Z1585 91),Z6146,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2582 82),Z6923,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u56 Z3275 56),(R Z7373 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,(R (R Z7378 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z783,Z4550,Z783,Z783⟩,⟨(R u91 Z1596 91),Z6162,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2587 82),Z6928,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3564,(R Z7644 u104 104),(R (R Z189 u72 72) u100 100)⟩,⟨Z1022,(R (R (R Z4810 u8 8) u72 72) u86 86),Z1022,Z1022⟩,⟨(R u36 Z1831 36),Z6566,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2778 u38 38),Z7027,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u27 Z518 27)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5091 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2169 u108 108),Z6729,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7151 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z686,Z4051,(R (R Z7819 u44 44) u108 108),Z686⟩,⟨Z1477,Z5596,Z1477,Z1477⟩,⟨Z2411,Z6846,Z2411,Z2411⟩,⟨Z3173,(R Z7271 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3312 u120 120),Z7428,(R u65 Z26 65)⟩,⟨Z815,(R (R Z4733 u8 8) u72 72),Z815,Z815⟩,⟨Z1641,Z6257,Z1641,Z1641⟩,⟨Z2646,Z6972,Z2646,Z2646⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3619,(R Z7665 u104 104),(R (R Z296 u72 72) u86 86)⟩,⟨(R u21 Z1053 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1901 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,Z7056,Z2832,Z2832⟩⟩,⟨⟨(R Z588 u44 44),Z3875,Z7759,(R Z588 u44 44)⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨(R u37 Z2284 37),Z6753,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),Z7173,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z708,Z4156,Z7837,Z708⟩,⟨Z1508,Z5986,Z1508,Z1508⟩,⟨Z2444,(R (R Z6864 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3197,Z7290,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7449,(R u65 Z62 65)⟩,⟨(R u82 Z923 82),(R (R Z4762 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1657,Z6452,Z1657,Z1657⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6993 u104 104),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3707,Z7684,(R u65 Z437 65)⟩,⟨Z1148,(R (R Z4888 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z6645 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2868 56),(R Z7110 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),Z621⟩,⟨(R u91 Z1384 91),Z5180,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z6776,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7199,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4210,Z724,Z724⟩,⟨Z1527,Z6034,Z1527,Z1527⟩,⟨(R Z2485 u104 104),Z6886,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3233,Z7337,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3445,(R (R Z7472 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R (R Z4782 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1761 u100 100),Z6514,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7011 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z488,Z3760,(R (R Z7715 u44 44) u108 108),Z488⟩,⟨(R Z1198 u85 85),Z5061,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z6696,Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z7133,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z670,(R (R Z4014 u8 8) u72 72),(R (R (R Z7800 u44 44) u104 104) u108 108),Z670⟩,⟨(R u27 Z1404 27),Z5409,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,(R (R Z6822 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u57 Z3112 57),Z7251,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z760,Z4414,Z760,Z760⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R Z2567 u18 18),Z6908,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3264,Z7357,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z3284 56),(R (R Z7382 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z793,Z4670,Z793,Z793⟩,⟨Z1618,Z6194,Z1618,Z1618⟩,⟨Z2616,Z6934,Z2616,Z2616⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3575,Z7649,(R (R Z193 u72 72) u100 100)⟩,⟨(R u82 Z1028 82),(R (R Z4815 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1879 37),(R (R Z6574 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7033,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R Z7745 u104 104),(R u91 Z544 91)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R Z5099 u86 86),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2207,Z6736,Z2207,Z2207⟩,⟨Z2946,(R (R Z7155 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z690,Z4114,(R (R Z7823 u44 44) u108 108),Z690⟩,⟨(R Z1495 u85 85),Z5735,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z6850,Z2421,Z2421⟩,⟨Z3179,(R (R Z7275 u44 44) u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3316 u120 120),Z7432,(R u65 Z30 65)⟩,⟨(R Z824 u72 72),(R (R Z4744 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1645,(R (R Z6266 u44 44) u108 108),Z1645,Z1645⟩,⟨(R u56 Z2652 56),Z6976,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3635,(R (R Z7670 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4848 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1936 101),(R Z6614 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7061 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z596,Z3880,Z7764,Z596⟩,⟨Z1352,Z5141,Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),(R Z7180 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,Z4164,Z7843,Z712⟩,⟨Z1512,Z5994,Z1512,Z1512⟩,⟨Z2451,(R (R Z6868 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3201,Z7298,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R Z7453 u104 104),(R u65 Z66 65)⟩,⟨(R (R u82 Z930 82) u86 86),(R (R Z4767 u8 8) u72 72),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6466 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2675,Z6998,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3719,Z7691,(R u65 Z450 65)⟩,⟨(R u21 Z1160 21),(R (R Z4895 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),Z6654,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2872 56),Z7114,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3988 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u91 Z1389 91),Z5191,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z6784,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3075 u44 44),(R (R Z7231 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z733,Z4246,Z733,Z733⟩,⟨Z1533,Z6056,Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z6892,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,Z7341,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3469,Z7476,(R u65 Z125 65)⟩,⟨(R u91 Z980 91),(R (R Z4787 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R Z6540 u104 104),Z1791,Z1791⟩,⟨(R u101 Z2734 101),(R Z7015 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z495,Z3778,Z7720,Z495⟩,⟨Z1202,(R Z5073 u86 86),Z1202,Z1202⟩,⟨Z2148,Z6713,Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z674,(R (R Z4023 u8 8) u72 72),(R Z7804 u104 104),Z674⟩,⟨(R u91 Z1424 91),(R Z5443 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,Z6829,Z2381,Z2381⟩,⟨(R u121 Z3136 121),Z7255,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,Z4478,Z765,Z765⟩,⟨(R u27 Z1560 27),Z6102,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,Z6913,Z2573,Z2573⟩,⟨Z3268,Z7361,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3296,Z7386,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z801 u8 8),Z4684,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1626,(R Z6204 u104 104),Z1626,Z1626⟩,⟨Z2627,(R (R Z6939 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨Z247,Z3599,Z7656,Z247⟩,⟨Z1032,(R (R Z4824 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z6588,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7043,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R (R Z7749 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5104,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z6741 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z7160,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z700,Z4126,(R (R Z7827 u44 44) u108 108),Z700⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨(R Z2432 u103 103),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3186,Z7279,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z7439,(R u65 Z34 65)⟩,⟨(R Z828 u72 72),(R (R (R Z4753 u8 8) u72 72) u86 86),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1649,Z6276,Z1649,Z1649⟩,⟨Z2656,Z6980,Z2656,Z2656⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3652,Z7674,(R (R Z349 u72 72) u103 103)⟩,⟨(R u21 Z1099 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1940 101),(R Z6624 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2860 56),Z7071,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z608,Z3884,(R (R (R Z7769 u44 44) u104 104) u108 108),Z608⟩,⟨(R u27 Z1364 27),Z5158,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6768,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),Z7190,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z716,Z4182,Z7849,Z716⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R Z2460 u44 44),Z6874,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3205,Z7302,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7463 u104 104),(R u65 Z70 65)⟩,⟨(R (R u82 Z934 82) u86 86),(R (R Z4771 u8 8) u72 72),(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6488,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7002 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z475,Z3745,Z7696,Z475⟩,⟨Z1182,Z4912,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z6664,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2876 56),Z7119,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z647,(R (R Z3994 u8 8) u72 72),Z7787,Z647⟩,⟨(R u91 Z1393 91),(R Z5215 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,Z6788,Z2361,Z2361⟩,⟨Z3096,Z7238,Z3096,Z3096⟩⟩,⟨⟨Z751,(R Z4322 u86 86),Z751,Z751⟩,⟨Z1542,Z6064,Z1542,Z1542⟩,⟨(R u121 Z2532 121),Z6897,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3251,Z7347,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7483,(R u65 Z130 65)⟩,⟨(R Z1011 u18 18),(R (R Z4797 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1815 u100 100),Z6548,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,(R (R Z7019 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z501,Z3786,(R Z7733 u104 104),Z501⟩,⟨(R u56 Z1210 56),Z5081,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2161,Z6721,Z2161,Z2161⟩,⟨(R u121 Z2933 121),Z7142,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z678,(R (R Z4032 u8 8) u72 72),(R Z7808 u104 104),Z678⟩,⟨(R u91 Z1428 91),(R Z5463 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z6835,Z2392,Z2392⟩,⟨(R u121 Z3143 121),Z7259,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z771,Z4506,Z771,Z771⟩,⟨(R u27 Z1572 27),(R Z6140 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2579,Z6920,Z2579,Z2579⟩,⟨(R u56 Z3272 56),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,Z7394,(R u65 Z22 65)⟩,⟨Z807,Z4722,Z807,Z807⟩,⟨Z1634,Z6226,Z1634,Z1634⟩,⟨Z2641,Z6943,Z2641,Z2641⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3614,(R Z7661 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1040,(R (R Z4836 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1892 101),Z6598,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2811 56),Z7047,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z560,Z3866,(R (R Z7753 u44 44) u108 108),Z560⟩,⟨(R Z1329 u18 18),Z5116,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2222,Z6745,Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z7168,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z704,Z4142,(R (R Z7831 u44 44) u108 108),Z704⟩,⟨Z1504,Z5852,Z1504,Z1504⟩,⟨Z2437,(R Z6860 u104 104),Z2437,Z2437⟩,⟨Z3193,Z7285,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7445 u104 104),(R u1 Z39 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4757 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1653,(R Z6318 u104 104),Z1653,Z1653⟩,⟨(R u56 Z2660 56),Z6986,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3665,Z7679,(R u1 Z411 1)⟩,⟨Z1109,(R (R Z4882 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1960 37),(R (R Z6638 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2864 56),Z7080,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3976 u8 8) u72 72),(R Z7773 u104 104),(R Z615 u108 108)⟩,⟨(R u91 Z1380 91),Z5172,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,(R (R Z6772 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z720,(R Z4194 u86 86),Z720,Z720⟩,⟨Z1520,Z6016,Z1520,Z1520⟩,⟨Z2471,Z6879,Z2471,Z2471⟩,⟨Z3209,Z7332,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R (R Z7468 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R (R Z4776 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),(R (R Z6506 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7007,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z483,Z3750,(R (R (R Z7705 u44 44) u104 104) u108 108),Z483⟩,⟨Z1194,(R Z4957 u86 86),Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z6682,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2880 56),Z7128,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z665,(R (R Z4002 u8 8) u72 72),Z7796,Z665⟩,⟨(R u27 Z1399 27),Z5297,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6792,Z2368,Z2368⟩,⟨(R Z3102 u108 108),Z7245,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z755,(R Z4360 u86 86),Z755,Z755⟩,⟨Z1549,(R (R Z6074 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2553,Z6902,Z2553,Z2553⟩,⟨Z3259,Z7353,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3524,Z7637,(R Z162 u8 8)⟩,⟨(R u82 Z1016 82),(R (R (R Z4802 u8 8) u72 72) u86 86),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u36 Z1824 36),Z6554,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u56 Z2764 56),Z7023,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z508,Z3823,Z7737,Z508⟩,⟨(R u56 Z1219 56),Z5086,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2165 u108 108),Z6725,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7146 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z682,(R (R Z4044 u8 8) u72 72),(R Z7814 u104 104),Z682⟩,⟨Z1447,(R Z5487 u86 86),Z1447,Z1447⟩,⟨Z2403,(R (R Z6841 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3155,(R Z7267 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z775,Z4536,Z775,Z775⟩,⟨(R u91 Z1586 91),Z6148,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2583 82),(R Z6924 u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3276,(R Z7374 u104 104),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3281 56),(R (R Z7379 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z784,Z4552,Z784,Z784⟩,⟨(R u91 Z1597 91),Z6166,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2588,Z6929,Z2588,Z2588⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3568,(R (R Z7645 u44 44) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨Z1025,(R (R (R Z4811 u8 8) u72 72) u86 86),Z1025,Z1025⟩,⟨(R u36 Z1834 36),Z6568,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2784,Z7028,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z3835,(R Z7742 u104 104),(R u27 Z522 27)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R Z5093 u86 86),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2170,Z6730,Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z687,Z4054,(R (R Z7820 u44 44) u108 108),Z687⟩,⟨Z1483,Z5674,Z1483,Z1483⟩,⟨Z2414,Z6847,Z2414,Z2414⟩,⟨Z3174,(R (R Z7272 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3313,Z7429,(R u65 Z27 65)⟩,⟨Z816,(R (R Z4734 u8 8) u72 72),Z816,Z816⟩,⟨Z1642,Z6260,Z1642,Z1642⟩,⟨Z2647,Z6973,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3620,(R (R Z7667 u44 44) u108 108),Z300⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4844 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R Z6606 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2845,Z7058,Z2845,Z2845⟩⟩,⟨⟨(R Z589 u44 44),Z3876,Z7760,(R Z589 u44 44)⟩,⟨(R u82 Z1347 82),Z5132,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2285 37),Z6754,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),Z7177,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z709,Z4160,Z7838,Z709⟩,⟨Z1509,Z5988,Z1509,Z1509⟩,⟨Z2445,(R (R Z6865 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3198,Z7295,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,Z7450,(R u65 Z63 65)⟩,⟨(R u82 Z924 82),(R (R Z4763 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1658,Z6454,Z1658,Z1658⟩,⟨(R u56 Z2665 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,Z7685,(R u65 Z441 65)⟩,⟨(R u21 Z1151 21),(R (R Z4889 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),(R (R Z6646 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2869 56),(R (R Z7111 u44 44) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z628,(R (R Z3983 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),Z628⟩,⟨(R u91 Z1385 91),Z5181,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7227,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,Z4226,Z726,Z726⟩,⟨Z1529,Z6038,Z1529,Z1529⟩,⟨(R (R Z2486 u104 104) u108 108),Z6889,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3234,Z7338,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,(R (R Z7473 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R (R Z4783 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1762 u100 100),Z6520,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7012 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z489,Z3762,(R (R Z7716 u44 44) u108 108),Z489⟩,⟨Z1199,Z5065,Z1199,Z1199⟩,⟨Z2135,Z6698,Z2135,Z2135⟩,⟨(R u57 Z2917 57),Z7134,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z671,(R (R Z4016 u8 8) u72 72),(R (R (R Z7801 u44 44) u104 104) u108 108),Z671⟩,⟨(R u91 Z1421 91),(R Z5431 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,Z6823,Z2378,Z2378⟩,⟨(R u57 Z3118 57),Z7252,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4420,Z761,Z761⟩,⟨(R u27 Z1554 27),Z6084,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,(R Z6909 u104 104),Z2568,Z2568⟩,⟨Z3265,Z7358,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,Z7383,(R u1 Z15 1)⟩,⟨Z796,Z4671,Z796,Z796⟩,⟨Z1620,Z6198,Z1620,Z1620⟩,⟨Z2621,Z6935,Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3589,Z7650,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1029 82),(R (R Z4817 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1880 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z7034,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R Z7746 u104 104),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5100 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,⟨(R u57 Z2947 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z691,Z4115,(R (R Z7824 u44 44) u108 108),Z691⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨Z2427,Z6851,Z2427,Z2427⟩,⟨Z3180,(R (R Z7276 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7434,(R u65 Z31 65)⟩,⟨(R Z825 u72 72),(R (R Z4745 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1646,(R (R Z6268 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u56 (R u36 Z2653 36) 56),Z6977,(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3637,(R (R Z7671 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4852 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1937 101),(R Z6616 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7062,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z602,Z3881,Z7765,Z602⟩,⟨(R u82 Z1353 82),Z5145,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2310 101),Z6760,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4168,Z7844,Z713⟩,⟨Z1513,(R Z5998 u104 104),Z1513,Z1513⟩,⟨Z2455,Z6869,Z2455,Z2455⟩,⟨Z3202,(R Z7299 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3388,(R (R Z7454 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 Z931 82) u86 86),(R (R Z4768 u8 8) u72 72),(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6468 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2677,Z6999,Z2677,Z2677⟩⟩,⟨⟨Z455,Z3722,Z7693,Z455⟩,⟨(R u21 Z1164 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u56 (R u36 Z2017 36) 56),Z6656,(R u56 (R u36 Z2017 36) 56),(R u56 (R u36 Z2017 36) 56)⟩,⟨(R u56 Z2873 56),Z7115,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z3990 u8 8) u72 72) u86 86),Z7783,(R Z642 u5 5)⟩,⟨(R u91 Z1390 91),Z5192,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R Z6785 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3076 u44 44),Z7232,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z739,Z4250,Z739,Z739⟩,⟨Z1536,Z6058,Z1536,Z1536⟩,⟨(R u121 Z2523 121),(R Z6893 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3245,Z7343,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3470,Z7477,(R u65 Z126 65)⟩,⟨(R u91 Z982 91),(R (R Z4788 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6542 u44 44) u108 108),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u101 Z2738 101),(R (R Z7016 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z497,Z3780,Z7721,Z497⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨Z2150,Z6715,Z2150,Z2150⟩,⟨(R u121 Z2930 121),Z7139,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z675,(R (R Z4024 u8 8) u72 72),(R Z7805 u104 104),Z675⟩,⟨(R u91 Z1425 91),(R Z5452 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6830,Z2382,Z2382⟩,⟨(R u121 Z3137 121),Z7256,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,Z4480,Z766,Z766⟩,⟨(R u27 Z1565 27),Z6124,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2574 82),Z6915,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3269 56),(R Z7362 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,Z7390,(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z4700,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1628,(R (R Z6206 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2630,Z6940,Z2630,Z2630⟩⟩,⟨⟨Z264,Z3602,Z7657,Z264⟩,⟨Z1033,(R (R Z4826 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6590,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z7044,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R (R Z7750 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5109,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z6742,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),Z7161,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z701,Z4128,(R (R Z7828 u44 44) u108 108),Z701⟩,⟨Z1501,Z5800,Z1501,Z1501⟩,⟨(R Z2433 u103 103),(R Z6857 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3187,Z7280,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7440,Z35⟩,⟨(R Z829 u72 72),(R (R Z4754 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1650,Z6280,Z1650,Z1650⟩,⟨(R u36 Z2657 36),Z6982,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3654,Z7676,(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1103 21),(R (R Z4869 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1941 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2861 56),Z7072,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z612,Z3885,(R Z7770 u104 104),Z612⟩,⟨(R u27 Z1377 27),Z5163,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6769,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2998,Z7191,Z2998,Z2998⟩⟩,⟨⟨Z717,Z4184,Z7850,Z717⟩,⟨Z1517,Z6008,Z1517,Z1517⟩,⟨(R Z2461 u44 44),Z6875,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3206,Z7303,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3415,(R Z7464 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 Z935 82) u86 86),(R (R Z4772 u8 8) u72 72),(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6494,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),Z7003,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z480,Z3746,(R (R Z7698 u44 44) u108 108),Z480⟩,⟨Z1183,Z4914,Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z6670,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2877 56),(R (R Z7121 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z648,(R (R Z3996 u8 8) u72 72),Z7791,Z648⟩,⟨(R u27 Z1395 27),(R Z5221 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6789,Z2362,Z2362⟩,⟨(R Z3099 u108 108),(R (R Z7241 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z752,(R Z4326 u86 86),Z752,Z752⟩,⟨Z1545,(R Z6070 u104 104),Z1545,Z1545⟩,⟨Z2537,Z6898,Z2537,Z2537⟩,⟨Z3252,Z7349,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z7484,Z139⟩,⟨(R Z1012 u18 18),(R (R (R Z4799 u8 8) u72 72) u86 86),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u36 Z1819 36),Z6550,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u56 Z2755 56),(R (R Z7020 u44 44) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z504,Z3787,(R (R Z7734 u44 44) u108 108),Z504⟩,⟨Z1212,Z5082,Z1212,Z1212⟩,⟨Z2162,Z6722,Z2162,Z2162⟩,⟨(R u121 Z2934 121),Z7143,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z679,(R (R Z4038 u8 8) u72 72),(R Z7811 u104 104),Z679⟩,⟨(R u91 Z1429 91),(R Z5474 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,Z6837,Z2395,Z2395⟩,⟨(R u121 Z3144 121),Z7261,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z772,Z4512,Z772,Z772⟩,⟨(R u91 Z1580 91),(R (R Z6142 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2580 82),Z6921,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R u56 Z3273 56),(R Z7371 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3306,Z7423,(R u65 Z23 65)⟩,⟨Z809,Z4726,Z809,Z809⟩,⟨Z1635,Z6252,Z1635,Z1635⟩,⟨Z2642,Z6944,Z2642,Z2642⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3615,(R Z7662 u104 104),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1044 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1893 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2813 56),Z7049,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z565,Z3868,Z7755,Z565⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨Z2276,Z6746,Z2276,Z2276⟩,⟨(R u57 Z2955 57),Z7169,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,Z4144,(R (R Z7832 u44 44) u108 108),Z705⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨Z2438,(R Z6861 u104 104),Z2438,Z2438⟩,⟨Z3194,Z7287,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R (R Z7446 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 Z911 82),(R (R Z4759 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1654,(R (R Z6321 u44 44) u108 108),Z1654,Z1654⟩,⟨(R u36 Z2661 36),Z6988,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3666,Z7680,(R u1 Z417 1)⟩,⟨Z1110,(R (R Z4883 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1961 37),(R (R Z6640 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2865 56),Z7107,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3978 u8 8) u72 72),(R Z7774 u104 104),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z5175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6773,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7195 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z721,Z4198,Z721,Z721⟩,⟨Z1524,Z6018,Z1524,Z1524⟩,⟨Z2477,Z6880,Z2477,Z2477⟩,⟨Z3210,Z7333,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,(R (R Z7469 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),(R (R Z4777 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1755,(R (R Z6508 u44 44) u108 108),Z1755,Z1755⟩,⟨Z2700,Z7008,Z2700,Z2700⟩⟩,⟨⟨Z484,Z3752,(R (R Z7712 u44 44) u108 108),Z484⟩,⟨(R Z1195 u85 85),(R Z4960 u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),Z6684,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2881 56),(R Z7129 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z666,(R (R Z4004 u8 8) u72 72),(R (R (R Z7797 u44 44) u104 104) u108 108),Z666⟩,⟨(R u27 Z1400 27),Z5354,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z6819,Z2371,Z2371⟩,⟨(R Z3103 u108 108),Z7248,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z757,(R Z4362 u86 86),Z757,Z757⟩,⟨(R Z1550 u86 86),(R (R Z6075 u44 44) u108 108),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2558,Z6905,Z2558,Z2558⟩,⟨Z3260,(R Z7354 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z175,Z3525,Z7638,Z175⟩,⟨(R u82 Z1018 82),(R (R (R Z4804 u8 8) u72 72) u86 86),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u36 Z1825 36),Z6556,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u56 Z2766 56),Z7024,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z509,Z3824,Z7738,Z509⟩,⟨(R Z1222 u8 8),(R Z5088 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2166 u108 108),Z6726,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2939 121),(R Z7148 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z683,(R (R Z4046 u8 8) u72 72),(R Z7816 u104 104),Z683⟩,⟨(R u21 Z1455 21),(R Z5492 u86 86),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2404,Z6843,Z2404,Z2404⟩,⟨Z3158,(R Z7268 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z776,Z4542,Z776,Z776⟩,⟨(R u91 Z1590 91),Z6150,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R (R Z6925 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3277,(R Z7375 u104 104),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40306 ok40306)
