import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s10571 : Store4 := (node (node (node (node (node (lf 286725) (lf 134155788370084) (lf 96766553096206) (lf 286725)) (node (lf 51129237069837) (lf 13872528070710259515448) (lf 15972810822) (lf 51129237069837)) (node (lf 7315234853) (lf 3260741) (lf 7315234853) (lf 7315234853)) (node (lf 12819226783) (lf 1035953271707844708) (lf 12819226783) (lf 12819226783))) (node (node (lf 4630618117) (lf 7449976939) (lf 130851816718356) (lf 4630618117)) (node (lf 10671538318) (lf 16980590836) (lf 76967961640972) (lf 10671538318)) (node (lf 1071961176664227982) (lf 3277149) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 11953868503918561476612) (lf 8486529186987256873000) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 85771370446980) (lf 7449927727) (lf 770080) (lf 85771370446980)) (node (lf 8412526037914533249156) (lf 3514795) (lf 8590688282) (lf 8412526037914533249156)) (node (lf 1098979476296319140) (lf 3187075) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7315628109) (lf 1466400) (lf 7315628109) (lf 7315628109))) (node (node (lf 14161191059) (lf 2056437) (lf 11811930160) (lf 14161191059)) (node (lf 1342104577880981538) (lf 3326235) (lf 129749620686916) (lf 1342104577880981538)) (node (lf 12752216242) (lf 1144021519413788718) (lf 12752216242) (lf 12752216242)) (node (lf 12839492372788972978204) (lf 81373255860236) (lf 12839492372788972978204) (lf 12839492372788972978204)))) (node (node (node (lf 548899) (lf 61029942616135) (lf 9530310670) (lf 548899)) (node (lf 2214830093) (lf 16980599003) (lf 15838576732) (lf 2214830093)) (node (lf 130304007577741) (lf 3211591) (lf 130304007577741) (lf 130304007577741)) (node (lf 4362477601) (lf 126456924405862) (lf 4362477601) (lf 4362477601))) (node (node (lf 10000375941) (lf 15906726115) (lf 557082) (lf 10000375941)) (node (lf 4362346521) (lf 140204511772910) (lf 1071933684510949388) (lf 4362346521)) (node (lf 106114751783085) (lf 3318163) (lf 106114751783085) (lf 106114751783085)) (node (lf 745551) (lf 9298185929530488422446) (lf 745551) (lf 745551))) (node (node (lf 9961593105864873598982) (lf 131407344877742) (lf 1048608) (lf 9961593105864873598982)) (node (lf 11745435815) (lf 3326221) (lf 6979878944) (lf 11745435815)) (node (lf 1515687) (lf 878307491728326696) (lf 1515687) (lf 1515687)) (node (lf 7449731143) (lf 1466462) (lf 7449731143) (lf 7449731143))) (node (node (lf 98966046916740) (lf 2056419) (lf 11812208688) (lf 98966046916740)) (node (lf 1417261) (lf 3522857) (lf 8590786654) (lf 1417261)) (node (lf 4362559533) (lf 1135014320561684532) (lf 4362559533) (lf 4362559533)) (node (lf 12913288357382577569822) (lf 9395798028) (lf 12913288357382577569822) (lf 12913288357382577569822)))) (node (node (node (lf 1597573) (lf 7047274597) (lf 9932324884) (lf 1597573)) (node (lf 6241361933) (lf 17114816699) (lf 15838576734) (lf 6241361933)) (node (lf 3288719375) (lf 3195211) (lf 3288719375) (lf 3288719375)) (node (lf 12953567408) (lf 139651063988344) (lf 12953567408) (lf 12953567408))) (node (node (lf 4764852231) (lf 110016824868412175078228012) (lf 15838576666) (lf 4764852231)) (node (lf 29140078370853) (lf 8658083965) (lf 738671707312914452) (lf 29140078370853)) (node (lf 105564995961004) (lf 3285391) (lf 105564995961004) (lf 105564995961004)) (node (lf 876635) (lf 1135032458745249876) (lf 876635) (lf 876635))) (node (node (lf 2214715405) (lf 8657952877) (lf 11006623780) (lf 2214715405)) (node (lf 1384489) (lf 3440913) (lf 129749620686880) (lf 1384489)) (node (lf 1564839) (lf 1135014319756378152) (lf 1564839) (lf 1564839)) (node (lf 7449731087) (lf 16577822828) (lf 7449731087) (lf 7449731087))) (node (node (lf 10330428900450345598996) (lf 8121131109) (lf 852036) (lf 10330428900450345598996)) (node (lf 368677) (lf 3326251) (lf 368677) (lf 368677)) (node (lf 11658900732827557789724) (lf 107214866939962) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 59930430971973) (lf 9396092940) (lf 59930430971973) (lf 59930430971973)))) (node (node (node (lf 1597587) (lf 7047258153) (lf 9932668948) (lf 1597587)) (node (lf 18144022454287) (lf 70926889492573) (lf 15972810856) (lf 18144022454287)) (node (lf 105015240155279) (lf 3342667) (lf 105015240155279) (lf 105015240155279)) (node (lf 565315) (lf 6641539521041959993372) (lf 565315) (lf 565315))) (node (node (lf 1171595) (lf 138554371817644) (lf 11811553312) (lf 1171595)) (node (lf 88255274414894044026257412) (lf 8658067521) (lf 6174572570) (lf 88255274414894044026257412)) (node (lf 1532083) (lf 3449251) (lf 1532083) (lf 1532083)) (node (lf 128657491771530) (lf 12013633548) (lf 128657491771530) (lf 128657491771530))) (node (node (lf 149536802717708) (lf 8657936489) (lf 11006902308) (lf 149536802717708)) (node (lf 96768366002340) (lf 3490073) (lf 1071953475719954480) (lf 96768366002340)) (node (lf 8120639513) (lf 1135014320024813612) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 16576741444) (lf 6241869851) (lf 6241869851))) (node (node (lf 10404369013426366930962) (lf 16443547829) (lf 753734) (lf 10404369013426366930962)) (node (lf 7315234829) (lf 3547567) (lf 7315234829) (lf 7315234829)) (node (lf 17114341567) (lf 1135014321366990912) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 81373390077966) (lf 130307497681061) (lf 130307497681061))))) (node (node (node (node (lf 286727) (lf 1099008066820260004) (lf 9530015758) (lf 286727)) (node (lf 6241361947) (lf 13872496543863466164280) (lf 1048646) (lf 6241361947)) (node (lf 7315234829) (lf 3293509) (lf 7315234829) (lf 7315234829)) (node (lf 17114325167) (lf 125357412778084) (lf 17114325167) (lf 17114325167))) (node (node (lf 2483200005) (lf 893035) (lf 9933160468) (lf 2483200005)) (node (lf 12751986830) (lf 16980590828) (lf 76971988172812) (lf 12751986830)) (node (lf 1450033) (lf 3293533) (lf 1450033) (lf 1450033)) (node (lf 11953940561512599404548) (lf 1026913082071089192) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 94567463469188) (lf 110621361574202983892762670) (lf 852000) (lf 94567463469188)) (node (lf 8412526040113556504708) (lf 3178765) (lf 90164517175328) (lf 8412526040113556504708)) (node (lf 1098977826827436180) (lf 3219847) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755149) (lf 12013928496) (lf 6241755149) (lf 6241755149))) (node (node (lf 1220629) (lf 2007267) (lf 11812012080) (lf 1220629)) (node (lf 1342130966160048162) (lf 3178789) (lf 130849266532420) (lf 1342130966160048162)) (node (lf 137451705688242) (lf 878307492533633076) (lf 137451705688242) (lf 137451705688242)) (node (lf 105181121517887267174711324) (lf 9395453964) (lf 105181121517887267174711324) (lf 105181121517887267174711324)))) (node (node (node (lf 9518817198302440767492) (lf 135255904018658) (lf 129751902421006) (lf 9518817198302440767492)) (node (lf 51129505521677) (lf 16980598971) (lf 15972810844) (lf 51129505521677)) (node (lf 130303739076749) (lf 3227975) (lf 130303739076749) (lf 130303739076749)) (node (lf 8657575985) (lf 1135033563021803622) (lf 8657575985) (lf 8657575985))) (node (node (lf 11074117765) (lf 16846266603) (lf 753690) (lf 11074117765)) (node (lf 303139) (lf 1148555360443678910) (lf 78067473268750) (lf 303139)) (node (lf 106114751783081) (lf 3244397) (lf 106114751783081) (lf 106114751783081)) (node (lf 876623) (lf 9298023806540972556346) (lf 876623) (lf 876623))) (node (node (lf 86871016292486) (lf 139654017663150) (lf 96768029491236) (lf 86871016292486)) (node (lf 15503532199) (lf 3211535) (lf 129749620391968) (lf 15503532199)) (node (lf 1564851) (lf 1026927928699289640) (lf 1564851) (lf 1564851)) (node (lf 5302181903) (lf 1466472) (lf 5302181903) (lf 5302181903))) (node (node (lf 98966516703364) (lf 1859763) (lf 573508) (lf 98966516703364)) (node (lf 3288703013) (lf 3162411) (lf 1071986461069115496) (lf 3288703013)) (node (lf 3959857181) (lf 1144021519816441908) (lf 3959857181) (lf 3959857181)) (node (lf 15504023779) (lf 9395814412) (lf 15504023779) (lf 15504023779)))) (node (node (node (lf 1204359) (lf 8121032807) (lf 9932374036) (lf 1204359)) (node (lf 1286292) (lf 16846250171) (lf 15972810846) (lf 1286292)) (node (lf 7449468943) (lf 3244363) (lf 7449468943) (lf 7449468943)) (node (lf 106115624272048) (lf 1144052856904466556) (lf 106115624272048) (lf 106115624272048))) (node (node (lf 10134610055) (lf 139104127590573) (lf 15972810778) (lf 10134610055)) (node (lf 55528357437477) (lf 8658083961) (lf 738671709057744916) (lf 55528357437477)) (node (lf 105564995961000) (lf 3309935) (lf 105564995961000) (lf 105564995961000)) (node (lf 12175328519692063703106) (lf 1135032458745249878) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 3288457229) (lf 8657952873) (lf 11006705700) (lf 3288457229)) (node (lf 57727649128485) (lf 3457297) (lf 129750962896928) (lf 57727649128485)) (node (lf 1564823) (lf 1144021519011135528) (lf 1564823) (lf 1564823)) (node (lf 119860928987282) (lf 15973376110) (lf 119860928987282) (lf 119860928987282))) (node (node (lf 1261038683667218452) (lf 8121131093) (lf 15838576708) (lf 1261038683667218452)) (node (lf 7315234853) (lf 3178813) (lf 7315234853) (lf 7315234853)) (node (lf 12953575611) (lf 1144021520219095098) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 129751768203276) (lf 59930430971941) (lf 59930430971941)))) (node (node (node (lf 1597603) (lf 66527500738601) (lf 9932685332) (lf 1597603)) (node (lf 52229017165851) (lf 8658067565) (lf 1048680) (lf 52229017165851)) (node (lf 131403519221903) (lf 3178845) (lf 131403519221903) (lf 131403519221903)) (node (lf 581699) (lf 7084387480700872769566) (lf 581699) (lf 581699))) (node (node (lf 1155085) (lf 138554371768492) (lf 557088) (lf 1155085)) (node (lf 99517413531813) (lf 8658034753) (lf 6308790298) (lf 99517413531813)) (node (lf 1466531) (lf 3473785) (lf 1466531) (lf 1466531)) (node (lf 6241755205) (lf 16577036300) (lf 6241755205) (lf 6241755205))) (node (node (lf 1225005489071439884) (lf 7315726385) (lf 11811717168) (lf 1225005489071439884)) (node (lf 101166412513444) (lf 3162395) (lf 1071953475720249392) (lf 101166412513444)) (node (lf 12953526453) (lf 1144021519279570988) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 135805658841156) (lf 6376087579) (lf 6376087579))) (node (node (lf 1286173) (lf 991351) (lf 770118) (lf 1286173)) (node (lf 3288703013) (lf 3178821) (lf 3288703013) (lf 3288703013)) (node (lf 12819325103) (lf 1144021520621748288) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 9529671694) (lf 134706081079461) (lf 134706081079461))))) (node (node (node (node (lf 286739) (lf 134156258156708) (lf 9530212366) (lf 286739)) (node (lf 2214830101) (lf 17114833147) (lf 770140) (lf 2214830101)) (node (lf 97318390243469) (lf 3342661) (lf 97318390243469) (lf 97318390243469)) (node (lf 17114325151) (lf 1135032463510175844) (lf 17114325151) (lf 17114325151))) (node (node (lf 4630683653) (lf 909419) (lf 262170) (lf 4630683653)) (node (lf 2214846489) (lf 16980541676) (lf 76971988221964) (lf 2214846489)) (node (lf 401449) (lf 3342685) (lf 401449) (lf 401449)) (node (lf 97926681115943859833552900) (lf 1035920281325846568) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 1171471) (lf 140203773452463) (lf 15838576672) (lf 1171471)) (node (lf 3154452519) (lf 3260685) (lf 90166933094432) (lf 3154452519)) (node (lf 1515699) (lf 125357412614168) (lf 1515699) (lf 1515699)) (node (lf 7315496973) (lf 1466436) (lf 7315496973) (lf 7315496973))) (node (node (lf 85771907383428) (lf 2007251) (lf 129754184122416) (lf 85771907383428)) (node (lf 1342130966965370924) (lf 3309861) (lf 8590704732) (lf 1342130966965370924)) (node (lf 16778748082) (lf 107214463991860) (lf 16778748082) (lf 16778748082)) (node (lf 12839492372788570325020) (lf 9395503116) (lf 12839492372788570325020) (lf 12839492372788570325020)))) (node (node (node (lf 1106053) (lf 135255434215590) (lf 130851414065166) (lf 1106053)) (node (lf 6241394717) (lf 17114816747) (lf 1048668) (lf 6241394717)) (node (lf 129754184655012) (lf 3293511) (lf 129754184655012) (lf 129754184655012)) (node (lf 106115624272048) (lf 1144040762276560998) (lf 106115624272048) (lf 106115624272048))) (node (node (lf 11074183301) (lf 1941613) (lf 770074) (lf 11074183301)) (node (lf 1351717) (lf 140204511772862) (lf 78072305451022) (lf 1351717)) (node (lf 106114751766697) (lf 3309933) (lf 106114751766697) (lf 106114751766697)) (node (lf 745539) (lf 9298185936127558189114) (lf 745539) (lf 745539))) (node (node (lf 95667109314694) (lf 139654017630382) (lf 11006410788) (lf 95667109314694)) (node (lf 15503515811) (lf 3244303) (lf 129749620588576) (lf 15503515811)) (node (lf 1466535) (lf 1035935127954047016) (lf 1466535) (lf 1466535)) (node (lf 7449862223) (lf 2023528) (lf 7449862223) (lf 7449862223))) (node (node (lf 2080579607) (lf 9224480056518695862450) (lf 753732) (lf 2080579607)) (node (lf 401453) (lf 3195179) (lf 401453) (lf 401453)) (node (lf 8389091381) (lf 878307492936286266) (lf 8389091381) (lf 8389091381)) (node (lf 15504007331) (lf 9395994636) (lf 15504007331) (lf 15504007331)))) (node (node (node (lf 1597575) (lf 7047274537) (lf 90169885884436) (lf 1597575)) (node (lf 1286284) (lf 16846119099) (lf 1048670) (lf 1286284)) (node (lf 97318524477583) (lf 3260747) (lf 97318524477583) (lf 97318524477583)) (node (lf 12953518256) (lf 1135009369000722456) (lf 12953518256) (lf 12953518256))) (node (node (lf 11208351879) (lf 138554371817700) (lf 1048602) (lf 11208351879)) (node (lf 55528894308389) (lf 8658083905) (lf 6174277658) (lf 55528894308389)) (node (lf 105564995944616) (lf 3482023) (lf 105564995944616) (lf 105564995944616)) (node (lf 1925315) (lf 1035953266674679908) (lf 1925315) (lf 1925315))) (node (node (lf 3288604687) (lf 7449944113) (lf 129753378816036) (lf 3288604687)) (node (lf 89464347826477860678582308) (lf 3424537) (lf 90168544165924) (lf 89464347826477860678582308)) (node (lf 9076653869361316282518) (lf 878307491996762156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51132995510293) (lf 98418102403120) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 10404224882845128286226) (lf 16980549861) (lf 15972810820) (lf 10404224882845128286226)) (node (lf 368653) (lf 3326269) (lf 368653) (lf 368653)) (node (lf 12953575599) (lf 1026927930309902400) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 130851279847436) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 7158066364012550996100) (lf 8121032745) (lf 9932963860) (lf 7158066364012550996100)) (node (lf 52229017165839) (lf 8658067549) (lf 130857722298476) (lf 52229017165839)) (node (lf 131403384938639) (lf 3195229) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 9298185920734395400222) (lf 1728707) (lf 1728707))) (node (node (lf 9887797121271134789636) (lf 1957999) (lf 573472) (lf 9887797121271134789636)) (node (lf 6641602578041397330052) (lf 3293443) (lf 6979878938) (lf 6641602578041397330052)) (node (lf 3557072917) (lf 3506553) (lf 3557072917) (lf 3557072917)) (node (lf 7315497029) (lf 12013649934) (lf 7315497029) (lf 7315497029))) (node (node (lf 1812111379) (lf 8657936433) (lf 11811733552) (lf 1812111379)) (node (lf 101166882300068) (lf 3277083) (lf 6980075588) (lf 101166882300068)) (node (lf 12953526441) (lf 107214061633582) (lf 12953526441) (lf 12953526441)) (node (lf 16779010258) (lf 135805658841192) (lf 16779010258) (lf 16779010258))) (node (node (lf 2214830107) (lf 2089207) (lf 852038) (lf 2214830107)) (node (lf 7315267629) (lf 3195205) (lf 7315267629) (lf 7315267629)) (node (lf 12819325087) (lf 13087211604) (lf 12819325087) (lf 12819325087)) (node (lf 134156258156770) (lf 9529720846) (lf 134156258156770) (lf 134156258156770))))) (node (node (node (node (lf 548883) (lf 1892455) (lf 9530228750) (lf 548883)) (node (lf 51129505521685) (lf 16980599019) (lf 852060) (lf 51129505521685)) (node (lf 130304007577765) (lf 3162439) (lf 130304007577765) (lf 130304007577765)) (node (lf 1581121) (lf 1144039662764933220) (lf 1581121) (lf 1581121))) (node (node (lf 4630814725) (lf 16040960235) (lf 11811553306) (lf 4630814725)) (node (lf 4362346527) (lf 70927023726687) (lf 76972793823244) (lf 4362346527)) (node (lf 97318524526761) (lf 3211615) (lf 97318524526761) (lf 97318524526761)) (node (lf 12027736546106338197510) (lf 9298023798844391161900) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 3154370575) (lf 139654017663206) (lf 15972810784) (lf 3154370575)) (node (lf 6912548903) (lf 3293453) (lf 1062939679260966944) (lf 6912548903)) (node (lf 1564857) (lf 107212853379100) (lf 1564857) (lf 1564857)) (node (lf 6375989319) (lf 1466460) (lf 6375989319) (lf 6375989319))) (node (node (lf 98966516703378) (lf 2007219) (lf 130853695766576) (lf 98966516703378)) (node (lf 1342130966965354530) (lf 3457321) (lf 129750962896988) (lf 1342130966965354530)) (node (lf 137451705688242) (lf 107214464286772) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825364451359) (lf 96766418878476) (lf 69825364451359) (lf 69825364451359)))) (node (node (node (lf 1204357) (lf 1108016365720846502) (lf 9530507278) (lf 1204357)) (node (lf 6241361941) (lf 17114816731) (lf 852062) (lf 6241361941)) (node (lf 1433647) (lf 3162443) (lf 1433647) (lf 1433647)) (node (lf 12953567416) (lf 138551552344184) (lf 12953567416) (lf 12953567416))) (node (node (lf 1105927) (lf 7315693613) (lf 851994) (lf 1105927)) (node (lf 55528088969251) (lf 140204243271870) (lf 78073916260366) (lf 55528088969251)) (node (lf 97318457409704) (lf 3342701) (lf 97318457409704) (lf 97318457409704)) (node (lf 876611) (lf 9298185939426093072448) (lf 876611) (lf 876611))) (node (node (lf 95668115988618) (lf 7449976937) (lf 11006607396) (lf 95668115988618)) (node (lf 15503581351) (lf 3326223) (lf 8590688288) (lf 15503581351)) (node (lf 1466519) (lf 107213658980392) (lf 1466519) (lf 1466519)) (node (lf 6375989263) (lf 15839158380) (lf 6375989263) (lf 6375989263))) (node (node (lf 5838675991) (lf 2007157) (lf 770116) (lf 5838675991)) (node (lf 7315267629) (lf 3309867) (lf 7315267629) (lf 7315267629)) (node (lf 11658900736126495326236) (lf 107214866645050) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1876069) (lf 9396011020) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1597579) (lf 8121032805) (lf 96766955749396) (lf 1597579)) (node (lf 1302559) (lf 2072701) (lf 15838576744) (lf 1302559)) (node (lf 131403519221927) (lf 3293515) (lf 131403519221927) (lf 131403519221927)) (node (lf 1597507) (lf 1135032458745249816) (lf 1597507) (lf 1597507))) (node (node (lf 1155211) (lf 130307833233580) (lf 11006148640) (lf 1155211)) (node (lf 88255274378863047984037892) (lf 8658067577) (lf 90164517175322) (lf 88255274378863047984037892)) (node (lf 1482931) (lf 3252619) (lf 1482931) (lf 1482931)) (node (lf 1925339) (lf 1135032458745413732) (lf 1925339) (lf 1925339))) (node (node (lf 3288604685) (lf 8657952817) (lf 130852890460196) (lf 3288604685)) (node (lf 10920940896786848227366) (lf 3473689) (lf 96761721421872) (lf 10920940896786848227366)) (node (lf 8120639529) (lf 107213927415852) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 135801497747504) (lf 6376104027) (lf 6376104027))) (node (node (lf 10404369013426501156891) (lf 16980549813) (lf 1048644) (lf 10404369013426501156891)) (node (lf 892973) (lf 3350935) (lf 892973) (lf 892973)) (node (lf 12953575583) (lf 107215269593152) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 9396289548) (lf 59930162274341) (lf 59930162274341)))) (node (node (node (lf 2483134469) (lf 1925227) (lf 129752305074196) (lf 2483134469)) (node (lf 52228882915343) (lf 8389501021) (lf 15838740588) (lf 52228882915343)) (node (lf 855780697969049742) (lf 3244381) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1859779) (lf 9297996775047603634216) (lf 1859779) (lf 1859779))) (node (node (lf 774704907278172292) (lf 8523735143) (lf 753696) (lf 774704907278172292)) (node (lf 8412490009117514285188) (lf 3318163) (lf 129749620391962) (lf 8412490009117514285188)) (node (lf 101716973625493) (lf 3539321) (lf 101716973625493) (lf 101716973625493)) (node (lf 5167947789) (lf 12013699092) (lf 5167947789) (lf 5167947789))) (node (node (lf 10134659219) (lf 8657903665) (lf 11811913776) (lf 10134659219)) (node (lf 3959808045) (lf 3293467) (lf 6980091972) (lf 3959808045)) (node (lf 483355) (lf 1135014320159031342) (lf 483355) (lf 483355)) (node (lf 12839352759550854397980) (lf 78074720927756) (lf 12839352759550854397980) (lf 12839352759550854397980))) (node (node (lf 1946378253) (lf 2023655) (lf 15838576710) (lf 1946378253)) (node (lf 3020201997) (lf 3227973) (lf 3020201997) (lf 3020201997)) (node (lf 17114325179) (lf 139651063988308) (lf 17114325179) (lf 17114325179)) (node (lf 129757741858980) (lf 90169483231246) (lf 129757741858980) (lf 129757741858980))))))
set_option maxRecDepth 524288 in
private def p10571 : Prog := (q (q (ReplayFast.packedGroup 6 0x8e4176823680ef0bac19a407589e2038a002c07500ee00140d880e68a47040c291840a82430524090452380a211120a3c051088504860a3812089fb06fc010809109fa0b2614e84a4826705cc099418b82f2092a081c1bf0042148c1648523037e00842048103011200f4161848705b6062c2174523888609642244521831e04ca204c44300a21022182c25108b10b260f881a3060a0b24081808900790a260e6809105110bae17580e28147031c0ab80a28a3f07dc17f43cd839e0af20bfc3cd02fd14760fb81f108a5144614d82fe80cb068c048806480f3057c03f8079051109b614c81e083c707540eb81e280d300b403440b783ea02da09fc1d704da0682007c13f001d03ae0fa80eb0a210bfe0de81a305fe08c228dc083031507960d081d5010e0794180429385260592287c07d02be143a262c1f703e2131228cc29f070906ce0ec80830365145e2808331863606a218cc319046105de04381d50661046608c804f02ee04c2250c03b094113f627e803c8a2b076404081e08a2706dc11c4511815602da071c0ab01c507360eb82250399143e0ed809b00ed00d601a8504817b004400d80bc827305cc09c450d84c209a4100450b825e04c40ae80da85db09d410040b7804e02da0a9c0ef05d9019e0ac81528013009c03340078012001a19ac02706690bde01282f6854f072c15341a5837a06920c1c183048d0d0e04383428673067419c45018336075c0e382bc816f02dc0d144ab83ae0732038c06f00e105060ad827702810c4e0af842481cb057c25540e182f6092a03cc50105b6039407081b1000a01e2172c107047103e607c81c5838a00f2136c1050625062e0ec815f04da0014172416f831605ba187c097009d06be0188282835b03fc01e416f853a05ba003c1ad000e06bc136815f05be0b9e15f80e684db057c041807883f307ec0fc826c8367088c07b815f03660c3c16e82bf00f2001414341a9811a075c0e081a885cb0b6c280807701c2025c17240a381aa028c0d340d78436035a032c2e70079012601881cb0091017e016800f00ca04dc02f42a78062059a0f2c4fb03c907a615381e883c70a7c0f1432585de078a17ac2f5064914260af817d05e20392144c2c300790a1e11180e684f70a1c14481b882a709cc038815304f512d61138238894b075c0f040dd805603720e9c23b046e0a1c0e942e5821e013a02fc05f02a902de17280b680d7072403541a5804e07dc0d244a384460af21a1c1bb03aa0684177833086830a640f241a1804a068219bc1090a050ab608982ac862b13ec0d941cd839a0af2115c22b0079038e11280e285070724141400b857e002a01fc10b005600fa115c2e7034508a611581d3845209b20a1c279028501ae112831080cf072418a406180c2074a007c06b001e019a0d0c1bb03410cd60fa81a2834307540d0433383de08da198c1d703bd0c560fa8314862f0c1c17d43158346082417d830702cd0ab602482ad01c50bb6176822302220c4400480e285f3038c178817c85ef07540d242838412059a140c11b0a09000e001804881bb00dc06e41a1833206820d2c1990349068e0cc81a284f709ec14041a784f60a0a0b3c19b034d04e609c816685d30be417442f585ee0bd2178c2f705e10b8617b82e0859f0bdc167431186860c42169c33505a50c2e19b830a857b0d0415e41b3862a06ca189c31303650c4618881b2861f0c5c0d942bd861e06ca005c2bd0015032e13f80ca854709f415141eb84fe07aa0b2c13902c90aae13e82aa83a706740e9403f806e00fa157c27d055d083613f820c841f09fc107420b84fe082a025c0390095010601b804086530ca419941ab823609220d4c29f03c104760d481aa809b00e401a811d00990c8e191823086430afc16f42ef86420cc4180428f851e0a42175c2ef05d51286250808900fa023425144a1894a024404184a0894b129403f84b487970a6c14f84ce867b015c1fa433b80f2001407342ef86820bea027c039009d06ae17781aa8673067c136432d85d60d0417942ef85de0ca40af82df00ed06ae0d5832c80d304fc03442c985ee0b2218ec34306390cb60af80e485bb0cc416e432386460c66194832c82c304e40b0417d863206ca0b0c17d02c10bf61a182fc85cf0b2417b83048197032c10640c982ea0324095811e855303240904183830609220bfc3cb02a9058e0bf8162854b09f414282a881af055c13d80d682c704e40b14153854a0cf20a1c1370285035e06b828301470b9c19a833a814302840a980a285ab0ce416a41eb83d608320b3c28b02cd0b66142826c813f027c21242c184ea0a1415042a585820b620a0c13702810a8e14282aa840b0a9413082a283ff04e40b0419583fe098c1024191832a051c0c84507828e054406d432b8056140a021c037021600ac02142ff8656041619b82fe81bb041402140d981b2052406e450580720132281c037008514061a082ea89ff056c0c744fd858a13ee198832089f306640de81f7004e068a15fc2bf05dd13de11381b88173009c0cc81a301720b96181832905c913d6113823685db0d0c17642ad855a0bb2279c02701a607d405b430786820c1a278c2eb06820b0a277c18509db0a1414842db86820b6a156c34305950a4613e82ac82c70a440b1424584fa0914107c0cf041d0e9610882190749) (q (ReplayFast.packedGroup 6 0x194064819d00e20e0c12f80c104660f541eb80ba81930aec032409184fa0a1419c407589b2082426b406f8246032406181b500de08dc083810901c601d41088213070501d607484e308a6137425381c30122090403a80e681c706d409180c9018601bc11b8109020e067c10581970702038c271845309ba129c00f81c30512137a071c217071101be0da80650192056411c80e302d206740fc82c100dd05a61ec825307b501be0da80650192056411c828b033e082c0b880c102fe05a41c88373042601ba0b4c2b302d206a61b8812b01be0d720bfc38905660e320b4c2b3047e0d3c10a84e282b3067c105823300e2049c096817d02b205842718113095905661ae82b706bd03260648470824f06d411c812900e103660cf819d017a08040e940c9836a036410382490356091c0b1821504260d3c1b8812701920d5c0b4837681b306d4032819f01b2032c10680e5019a05fc1c182c105ca01c4286815881b306d412380d9096a0b0427a417f80ca0adc10e834b05820d420bec015025214120b8c35b05660d5a060c0c1056a0aec1c8411785660d82060c37b05660dda038c07106f20adc1bb407185760ae41c7406588ee01c403283f68177038c14281f880cb03d40df80bb018206d424f823703de019424640bb8176040c23b400582be0012060c0c102e2067c08b820f024e058424d4171802a141423b8117017603a40cf81bf0812082c0b88065042e08441c44171895e01442674161821605161a6821d0711045e06081b5033e05140b081170492032c106814902a2148208bc19f022e083406c4161817603040b0811b0811058600a85050811051606081b5040e06ac124812701761024085c213042a0d3a06cc1b504920e24093821d0699030623480bb00ae112205dc07107ed02a613b80c080e301c405480bb01a7004419b8190815301c40a28109015102ee008850300e20424085846901b20d24069849a80e301c40b8819101760d240928468817705c40be819108d2127c03880fd06aa02ec1b1816106da05b4102837882c300540b0804b081e0154224417d802205c40bdc10d0a0505c624f84770022037428181950a3a03a4102851902e101c603880dd015311a40c4844880e311dc008850301d2126c0ca845903ea01c426980a90689034e069845882e70d2c10e838282e3139c03884d4829f122c202828108bd053606681eb048d033e0a8820d0305033612380cf04950076066820d033e00720a5c089084905160088502827706ec11c8237052e07bc0f040d784e2035a082c1d50332077c18d831f057a041410f833305ed04de0eb83cc801306fc00440db82f20a3a061c02d078902be11281c902f900b60b883c304d6099c016820101ba0ee40df802103de05341e78199041a068c17d817307920f1c17581cd07a500b60a2814d02e20f3c1e1813b026e02bc06d80dd020e030c1dc823b005a06fc14b83bf078207941e340af828a05340a7814b02fe09ac0574171878609ac133814d029605140a7822d02e2037410180db02fe02be10680ae817303dc038c0ab03ee088c0de84f9098602e4181816d00e105ce1de8051078105c608183b882cb08e4101415982f20a4208ac11508bd04ce0598452822b10fc02b83ec80f303d403c4035822a00d2072c1ef042e0d3c10c8382815f0e841d283a3076900ae0158040814f07041a040a5837e068a039c227009a046c17581eb009e092c277823480e3088c1734067833206ec0e640658042019202dc03909ed011e038804700ce0a7c14d8029066e140c074805b01ba139426a815f0a1e02ac190828680e3011c033829f05361302033c029066e011c033848880db08941564067853a127a02dc3cb099a0a7426940598a020bea023c06700b601640238029066e0374239806d03e601be0af84bc80db057c25b406783fe0374283813280b701640238029066e037402d817b0991016e02c804705ae00a4020807b0a0603a419b80dd00b60e7c09683ab01520e5202dc21908a6138405780b5050e0cb40b8405985ae00a419b80dd00b2016c0ca83ad03fe05840b980a680b701640238029066e016c0af84b880b703740af84bf096e070411181a909750166014833701ba065416b8037062601c41d6404781ba00a419b805900de065416b8503006e016c1ce8071075a019c1d48047009e0392033c129075e018c1d88397076e01b415d806680e30e141498165052a06e2037c4c502f6134202dc029066e03740ca82d700b2048c031803b0142011402d82d105aa0edc1d9839702b201c202cc029066e03740ca82d700c6131c0378059073901be052839680b3048c01d80a1076e0ecc1cb804502b201bc03982d300b1131e014833701ba147422a81f5092d029e1d780a70739130e013851e874708541d143a1843a084c10b83a082f705ec26381f509950b5e014833704090b4e16982d682f707c40f984c2826707fc0bd813289e3092c12380cf041901ae0cd806a85ef06ec17b428d851a06e20f0c1a305de078219dc24703060a3a191c09101cd05de0dd817683db070c28a40cd819a07b410642f18a0a060402542e185c20bc419d42ed860e0a9a075c0d301d5002e005828685d7046c1138248851303d414441a983520a7c080832281ab055c06a41ad839a0c6c25240e7803e06b2071c19f036a) (ReplayFast.packedGroup 6 0xc00e804707d101c60de845f08c6109c11180f702be07c40ec829f05c20cbc1184003800601c400ac227002901c600183e501220312001c199003a035c0238095088a110421c843f037a073c0eb80710005025600e804701c6007402a81bd008e066422f809508c1035e0cc83f307de0f941f681bd012b075c19881cf0945000e11180ef0222054c17c82cb0005007604a801d019f014402980910871025600e82270122039400ac037005a017c06a8235016a13c410681510029007600e847308e2096423b401d803a124404a846500aa111204ac01d008a025429183f2812b107c06e8455092e07d4244809501b1007600e80a7808a148a00ec01d014e117412d847c814f007405380d70825029e00e81cb014e06f40cc822304b6123c09f8486814f118422f83430871007606780dd003a106c23c847b0686036200ec0dd037a029c20a801d0839029e06e8037014e036606c843e814f00940e581bd0332147407081a305f60c0418384fb054e081c06a802d043e0af408281d503ae021c0538494820b06f400e8486819f0f841f783ed0446033a03fc22300fd038621b844f08b2021c0ea80e081cf096c24340e587ce01541f240e380aa1192070c2f705de029a06fc0510875033e0dd8199026e0c6c0bb83e4811f122c210808f08ad02461138091016a13c406784ec81b3111420984370892088c01281f701e60a6417f40d780aa105a048c22705ca024411a407f81ee144200ec0f30039001603f800481ab06dc19d40d38382145a064c1c30645031602a83e680db03c4055806c80d704d406481308093044c035824303ce012204ac1d70129023e08081d5011e0312068c25507e1006e0fb801a8197019c18d81768133026c220842d0132101a03ec0cb087e01f421540cd83b6142203bc0f100ed000600081c4819702340418424800f0f8c00383f2813701c404d40c98a0e0aa2063c429000f03dc00340c5853e06ec0fb81a5018a0c0c0d88318818b06ec19281a48183068418b81ae817f0b3c024409b87fa026c1fd40bd810e027a05dc11d000d001607a8004816f042405b406f80de00b2059c2930165001e0e08006816f06ec082406d83a201b205ac26304d20a8202fc05f002a0532054c10b015102ce0b180e103fd02c60c280148153033408f824a814706140c0824a813f07d400d4095810e006e0dd82f705de006a00ec0ab00390246286805f0522053200cc1f5037e0062040c173058501d616482f502dd01c604e809e80df019400bc0170541017e0a881eb0305016e040814a801f003c02f40118022016a032c01104f500b600881b8803b0cd405b82fb042a0bb200dc1d503bd001e00381b2802f09940ee401580220a3c146829080230044032801701820a1415280e70521004600a8011002e006c1bf834702f213fc1b2813902d60dba00dc065056600441be4015802e081406980948023006c092801700de00b40328011015a050400a8275003a0d9c05a8382803b02b40a08065056600740ad8074802b02b40cf8091040201d405a80ba8023005c00d80d1024a01bc016801500ca028c0084015833e06740b080e504fe01c413a82d88023005c037802d00ca114c054809107220044038817f047e136c06e84a9002e024400883dd00de0054081840909d60bc40be84ff01b1028e09280d1043a09cc22980a9012201c4051817e80e3067c008820a8037005c0da8065003601c40a280b1025613b412540b1828a038a038c0710322005c0c3812d025605c409c811701be0acc1b94071802e06440968357027206a200dc01700360d4c00ec17909d9006e03282b3069d0066010822a802f005c0ac8071024a0d4200bc01b08c602f4038821d02b20d42008c1b50022005c00a8019019a00741234071816202cc0bc8070816701c40ae801b032502c60ac81490725006e00d819f0162032c0598213017b05641c740b382b20e2a058c01b0162067c06581b5046a02cc0ac8379070a0e2c096812b06b20d7c124822f048213aa058c01b036a067c059815902920de41c9812d025605e411c80cb03fa092413082aa803705641c7801b06a2055c091819f00ca02cc0a48379072605e405f8129048a049c1ac838b043a031c05880d505d20cfc06284ff017903160da819f02ca09bc0d340b1815a02c205fc14907260324059837902f20aba00dc35102460e1400d835f018a035a00dc351070a086c1c2835100360044059837902520d6405f813282db023c0b640af833602ba052c0210149061e0bc82a282b30a5c0ac417385b6146a0b6c1c103c505a60e0826c8193056405980c906f1056e05a838682b3056415b806482b30194038814902b205e40c7816302b60dc40b6836682b30adc1c8414980ca0acc158838e8167061c038c07100c902c60cf80b101660da41c28279040502a600d801104ea02a20a2c1b5021705d40c5406f88e20194037825908e503260da819f01ce0924064818e81cb03940b940c98292083205dc38705660e0a03ac36705660daa037c47100ca01d40cf806f00e2030416080c90196039405d837481930e2410b838080df01bc032825f04a613640738075033e03240a4815d041a0512073c1b5033e033a064c06f031901d603280c90216081c03781b504be084c03a83770306038e0ae818c8193084405dc18700de))) (q (ReplayFast.packedGroup 6 0xc00c82970036005c06581ad00f6022c02883bb07c200d408c800e803706ec000800307ea124c240808b0042075c01f813b0636087c28040198122002400f81bb000608ec11c81ef043e00641fa8493090201640524019847607ec11c851302460244061801f00120064000800307760fbc11480cb00c20f8200cc23b03de024400f8009014a0bec0338017892a094c2474015802a006c00b800100da032414e82c509f607b401140178006014400ac01f000600541f88017000a002c12a83f4802f005400183f100e601141fa4015802a000407f80890032123a00ac001011203fc00b800500e6002400c84fd0935002e0058011802200e4113804d00be00b411a400b800a005c005400d80ae0016213809500060f9c07a84a108b600840df803d00f20b1c161810f057e0b6c0024003802a0074001800d08ca010c225801f08be06ec078842702e60bec19a8462801b003400e802500e60022012c00d00061222006c00d0376007a006c0dd008e000c00f800d004e115420f8497004a07d417b4027803a003400f803501ba011c08480010a1600c4087845100ee123a012c00305f6019c248400d803e0374023801d000600340398455083e125c06c80b70921003621080a70001000e00a800d0006119c1278462801b037402380030012007c047830504420a7c01381f702020bfa001c01d047a005400682810a0a012c087809701ee109c03e80bb0005003600f800d008201ec012801500e1009602380dd01721054012851d017201fc22c401d802a007405780bd0172007a00ac0150052010c22c80290086005412f845280530054015844f08aa000409180fd053e0624014402b8092014c01d832b01d200ac03d80010046057c0b982f302de127a029c0010446097424a80d3090500ee057825d0035005601d80150093039c244403b802a00ec00f81bb01d6125a01dc01f024602b400a800103120a7c0fb8205032206541d74029821a08140c883a6802b00ec00580150046000200ac01f002a057c05580fb0012020c0b982e305e613cc0b7849a804710ac00f842f086a10b41a18411004609642184023886a10bc043802307c6015c213807304a610ca011c047002a109c12a8432803f027c23a804908da007c239807308b603b4000808d085205cc0af82f302de11da00fc46b08de071c063401780ae0002005c01d00a1000600084470892094c221400180a6000421b800b07ca005c22280f3084a10fc2508081003d002e2248017088a002c12e84388017000421b801700a600a42098023084a0174055844501e60a04017843d02be066c00540298052011c0bd40018876005c222800107ca037421c825d0891000600b8445037a10940af80f700a612840108079000200f408782c7057e00161878004802f005c02982270072017a00bc0530072089c11a8065002e004201fc1c3094900de0348154806301ac1a1809e80130024245402d816a083406a401d803a018c0298031005a00fc0a180550142021409e8099073100c600e8063012500b60168037044e08d4113806e803b0074018402d817e027200ec0bf013a014c00e8227006e00b402380a1012a026c0c480870166057c1cd80db015102fe05f804900da014c0658030817f02fc023801c817f025412b801a817b025406e8054816f075c05e401f803e03e2001c003029d02be001840a813b000c206409580061002043c00307f501b6001840480ab000c1ff405380060ff2028c00307bd012600184028063000c203401d80060fe200dc003081d000616f82dd057e0b14000828680131234129848680070024001801b09150026004801b04a21232004c009003610fa004c01b08f200c4242809d0006122c036801d0012010c00d84888013006c00483ec808b094c1fb401d889e006e0248055008e037400d8415003a006c0248055012a074402980dd089a021c06e845108aa075c05b401d812a08840e0801b0092015406e804700a6007425984b1033212ac198401d803a006c024805501ba02540e880510899007600d804900aa0374228401b803a006c0228490803b0254127801b012a0944274401b808a012402a8047012a074400d81d7083e10640e0822103ee066401382bd05f6068a00dc01d00a6021c0eb8045093e006c23b401d80a6021c04e81d7008a02540e8801d064e0c740bb816908e5027e238825308ed01ae20e82530845011602480550006011408480dd00d6027c097815d0a0e063a04fc12102ea063a02ac05300aa1184029805508b602540e88049033206ec04f84170052140c0748427044a044c066409f812a032c0294095812a000c233800308ea012402380030842014c043804901ba000c249845703ae027c24c40a78686124a04ac05500a7025402980490872110c02384130876030421e409580a6095422140538006111a024c0490012000c1fa404980120fbc024809d00120f92024c1d700120fac02481bb07d101460eb81bb0332088418a816c8093044c05f80ae803b075c0f4400980a210f406f80a700120b34185801d00620a0c0a3400981be00240288440801306fc00e8053006207440288439088608240048283086e0c24186810705fa0ca405281ef046e087c024401d800601442234003803a033c001401d8006029c06f4003800610ec02a800308b6) (q (ReplayFast.packedGroup 3 0x40028489000200142488001000a02bc01c8007093a046c140804f08fe00bc0e380090612059c10380b104990026000800500060fcc0578007093a11fc00f81c703360a0401980130236013c0eb81c3006a0f441e782fd06220cd40d0821f08aa107c0518036800f00040028253093d00160018007000a0fb2003c0050012000400183eb038e001a004c00307de0016081801e80030024007810700160014001800101a20fd2000c0010012003c083800c801f00540074009802a0024007c0550022115c229825308b10026000800900160014001833d00120014000800300ae0342004c0910012007c0dd81990002) (ReplayFast.packedGroup 1 0x90006016c0e180f5000e00040028465092210c40af8075093d000e003800302290026001800707ce00041f9825d07ed001e0008005092e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10571 : (runProg 5 (evenMask 217) (s10571,get4 s10571 0) p10571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h77 h85 h94 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2267 100) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have good : Claims4 f s10571 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2591 u98 98) u116 116),(R (R Z6736 u4 4) u68 68),(R u1 Z6 1)⟩,⟨Z680,(R Z3075 u44 44),(R (R (R Z6854 u4 4) u68 68) u99 99),Z680⟩,⟨(R u30 Z1113 30),Z3637,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u91 Z1596 91),Z4676,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R u1 Z42 1),(R u37 Z2703 37),(R (R Z6762 u4 4) u68 68),(R u1 Z42 1)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z6917 u77 77) u80 80),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R Z1200 u85 85),Z3746,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z1734 u36 36),Z5403,(R Z1734 u36 36),(R Z1734 u36 36)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u56 Z2813 56),(R (R (R (R Z6788 u4 4) u68 68) u80 80) u111 111),(R (R Z295 u72 72) u102 102)⟩,⟨Z933,Z3337,(R (R (R Z7387 u77 77) u110 110) u128 128),Z933⟩,⟨(R Z1355 u94 94),Z3866,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z1913 37),(R (R (R Z5970 u4 4) u68 68) u80 80),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2931 121),(R (R (R Z6824 u4 4) u68 68) u111 111),(R u65 Z441 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z3449,(R (R Z7763 u98 98) u116 116),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z4420,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R Z2353 u48 48),(R (R Z6714 u4 4) u68 68),(R Z2353 u48 48),(R Z2353 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2600,(R (R (R Z6744 u4 4) u68 68) u116 116),(R u1 Z17 1)⟩,⟨(R u30 Z685 30),(R u121 Z3137 121),(R (R (R Z6871 u4 4) u68 68) u110 110),(R u30 Z685 30)⟩,⟨Z1137,Z3644,Z1137,Z1137⟩,⟨(R u30 Z1620 30),(R Z4700 u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩⟩,⟨⟨(R u65 Z66 65),(R u101 Z2732 101),(R (R (R (R Z6769 u4 4) u68 68) u77 77) u98 98),(R u65 Z66 65)⟩,⟨(R u8 Z794 8),(R (R Z3258 u111 111) u128 128),(R Z7032 u116 116),(R u8 Z794 8)⟩,⟨Z1229,Z3756,Z1229,Z1229⟩,⟨(R u37 Z1879 37),Z5575,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z2855 u103 103) u120 120),(R (R (R (R Z6792 u4 4) u68 68) u80 80) u128 128),(R Z326 u5 5)⟩,⟨(R u91 Z967 91),Z3380,(R (R (R Z7449 u80 80) u98 98) u116 116),(R u91 Z967 91)⟩,⟨(R u91 Z1380 91),Z4272,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z1970 37),(R (R (R Z6010 u4 4) u68 68) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R u121 Z2939 121),(R (R (R Z6828 u4 4) u68 68) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨Z1095,Z3515,(R (R (R Z7845 u111 111) u116 116) u128 128),Z1095⟩,⟨(R u30 Z1502 30),Z4464,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2406 u48 48),(R (R (R Z6721 u4 4) u68 68) u98 98),(R Z2406 u48 48),(R Z2406 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z2648 56),(R (R (R Z6748 u4 4) u68 68) u77 77),(R u65 Z23 65)⟩,⟨(R u30 Z691 30),(R u121 Z3144 121),(R (R (R Z6875 u4 4) u68 68) u111 111),(R u30 Z691 30)⟩,⟨(R u21 Z1151 21),Z3663,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z4728 u124 124),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z101 1),Z2778,(R (R (R Z6776 u4 4) u68 68) u77 77),(R u1 Z101 1)⟩,⟨Z894,(R u56 Z3266 56),(R Z7205 u98 98),Z894⟩,⟨(R (R Z1251 u72 72) u120 120),Z3823,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1885 37),(R Z5805 u106 106),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u8 Z355 8),(R u56 Z2861 56),(R (R (R Z6801 u4 4) u68 68) u111 111),(R u8 Z355 8)⟩,⟨Z989,Z3394,(R (R Z7483 u80 80) u116 116),Z989⟩,⟨(R u91 Z1387 91),Z4308,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z1974 37),(R (R Z6020 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R Z588 u44 44),(R u57 Z2948 57),(R (R (R (R Z6844 u4 4) u68 68) u98 98) u116 116),(R Z588 u44 44)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z3525,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u30 Z1525 30),(R Z4504 u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2553,(R (R (R Z6727 u4 4) u68 68) u116 116),Z2553,Z2553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z2660 56),(R (R (R Z6754 u4 4) u68 68) u98 98),(R u65 Z32 65)⟩,⟨Z726,Z3172,(R (R (R Z6879 u4 4) u68 68) u116 116),Z726⟩,⟨Z1182,Z3670,Z1182,Z1182⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5060,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z2803 u102 102) u120 120),(R (R (R Z6781 u4 4) u68 68) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨Z908,(R u56 Z3279 56),(R (R (R Z7356 u77 77) u98 98) u110 110),Z908⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3861,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z5954 u4 4) u68 68),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩⟩,⟨⟨(R (R u8 (R Z376 u4 4) 8) u40 40),(R u56 Z2870 56),(R (R (R Z6805 u4 4) u68 68) u128 128),(R (R u8 (R Z376 u4 4) 8) u40 40)⟩,⟨(R (R Z1038 u68 68) u116 116),Z3437,(R Z7650 u98 98),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u27 Z1404 27),Z4364,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R (R Z6556 u98 98) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R Z643 u5 5),(R u121 Z2981 121),(R (R (R (R Z6850 u4 4) u68 68) u99 99) u110 110),(R Z643 u5 5)⟩,⟨(R u21 Z1105 21),Z3620,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u91 Z1586 91),Z4548,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R (R Z6731 u4 4) u68 68),Z2574,Z2574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2592 u98 98),(R (R (R Z6738 u4 4) u68 68) u98 98),(R u1 Z10 1)⟩,⟨(R u30 Z681 30),(R Z3076 u44 44),(R (R (R (R Z6855 u4 4) u68 68) u99 99) u128 128),(R u30 Z681 30)⟩,⟨(R u30 Z1115 30),Z3639,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u91 Z1597 91),(R Z4684 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u1 Z43 1),(R u37 (R u21 Z2710 21) 37),(R (R (R Z6763 u4 4) u68 68) u128 128),(R u1 Z43 1)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z6926 u77 77) u110 110),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1201,Z3747,Z1201,Z1201⟩,⟨(R Z1735 u36 36),(R Z5405 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z2832,(R (R (R (R Z6789 u4 4) u68 68) u80 80) u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨Z934,Z3372,(R (R Z7401 u80 80) u98 98),Z934⟩,⟨(R Z1358 u94 94),Z3868,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z1914 37),(R (R Z5982 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨Z459,(R u121 Z2932 121),(R (R (R Z6825 u4 4) u68 68) u116 116),Z459⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3488,(R (R Z7764 u98 98) u116 116),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1496 u77 77) u94 94),Z4428,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2354,(R (R (R Z6715 u4 4) u68 68) u77 77),Z2354,Z2354⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2641 u99 99) u116 116),(R (R Z6745 u4 4) u68 68),(R (R u1 Z18 1) u5 5)⟩,⟨Z686,(R u121 Z3138 121),(R (R (R Z6872 u4 4) u68 68) u110 110),Z686⟩,⟨Z1140,Z3645,Z1140,Z1140⟩,⟨(R u30 Z1621 30),Z4704,(R u30 Z1621 30),(R u30 Z1621 30)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 Z2734 101),(R (R (R (R Z6773 u4 4) u68 68) u77 77) u110 110),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z3259 u128 128),(R (R Z7053 u77 77) u80 80),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1232,Z3813,Z1232,Z1232⟩,⟨(R u37 Z1880 37),Z5661,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z2856 u103 103) u120 120),(R (R Z6794 u4 4) u68 68),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z971 91),Z3384,(R (R Z7450 u80 80) u98 98),(R u91 Z971 91)⟩,⟨(R u91 Z1383 91),Z4292,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z1971 37),(R (R (R Z6014 u4 4) u68 68) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R u121 Z2943 121),(R (R (R (R Z6839 u4 4) u68 68) u98 98) u99 99),(R (R Z511 u76 76) u106 106)⟩,⟨(R u21 Z1096 21),Z3517,(R Z7849 u116 116),(R u21 Z1096 21)⟩,⟨(R u30 Z1506 30),Z4468,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z6722 u4 4) u68 68) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z2652 56),(R (R (R Z6749 u4 4) u68 68) u80 80),(R u65 Z25 65)⟩,⟨(R (R (R (R Z720 u77 77) u80 80) u94 94) u110 110),(R u121 Z3149 121),(R (R (R Z6876 u4 4) u68 68) u111 111),(R (R (R (R Z720 u77 77) u80 80) u94 94) u110 110)⟩,⟨(R u21 Z1164 21),Z3665,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1657 u80 80) u128 128),Z4732,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z125 65),Z2797,(R (R (R Z6777 u4 4) u68 68) u77 77),(R u65 Z125 65)⟩,⟨Z896,(R u56 Z3269 56),(R Z7210 u111 111),Z896⟩,⟨(R (R Z1252 u72 72) u120 120),Z3824,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5826 u107 107),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u8 Z356 8),(R u56 Z2864 56),(R (R (R Z6802 u4 4) u68 68) u116 116),(R u8 Z356 8)⟩,⟨Z1002,Z3395,(R (R Z7487 u80 80) u128 128),Z1002⟩,⟨(R u91 Z1388 91),Z4312,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2112 u106 106) u107 107),(R (R Z6022 u4 4) u68 68),(R (R Z2112 u106 106) u107 107),(R (R Z2112 u106 106) u107 107)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R u57 Z2949 57),(R (R (R Z6845 u4 4) u68 68) u98 98),(R (R Z589 u4 4) u44 44)⟩,⟨(R u21 Z1102 21),Z3598,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u91 Z1580 91),Z4512,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,(R (R Z6728 u4 4) u68 68),Z2554,Z2554⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2662,(R (R (R Z6755 u4 4) u68 68) u99 99),(R u65 Z33 65)⟩,⟨Z728,(R u30 Z3173 30),(R (R (R (R Z6880 u4 4) u68 68) u116 116) u128 128),Z728⟩,⟨Z1184,Z3742,Z1184,Z1184⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5247,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z247,(R (R Z2805 u102 102) u120 120),(R (R (R (R Z6783 u4 4) u68 68) u80 80) u98 98),Z247⟩,⟨Z920,(R u56 Z3282 56),(R (R (R Z7357 u77 77) u98 98) u111 111),Z920⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3862,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1910 37),(R (R Z5956 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R u56 Z2872 56),(R (R (R Z6819 u4 4) u68 68) u98 98),(R (R u8 Z377 8) u40 40)⟩,⟨(R (R Z1039 u68 68) u116 116),Z3441,(R Z7683 u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u91 Z1421 91),Z4368,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R Z6564 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z671,(R u57 (R u27 Z3003 27) 57),(R (R (R (R Z6851 u4 4) u68 68) u99 99) u111 111),Z671⟩,⟨(R u30 Z1106 30),Z3632,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u91 Z1590 91),Z4552,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R (R (R Z6732 u4 4) u68 68) u77 77),Z2585,Z2585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2593 u98 98) u116 116),(R (R (R Z6742 u4 4) u68 68) u110 110),(R u1 Z15 1)⟩,⟨(R u30 Z683 30),(R u121 Z3132 121),(R (R (R (R Z6869 u4 4) u68 68) u110 110) u111 111),(R u30 Z683 30)⟩,⟨Z1133,Z3641,Z1133,Z1133⟩,⟨(R u91 Z1598 91),Z4688,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u1 Z44 1),(R u37 (R u21 Z2716 21) 37),(R (R (R (R Z6764 u4 4) u68 68) u77 77) u80 80),(R u1 Z44 1)⟩,⟨(R u8 Z782 8),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R Z6940 u80 80) u110 110),(R u8 Z782 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z3749,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1737,(R Z5409 u124 124),Z1737,Z1737⟩⟩,⟨⟨Z300,Z2850,(R (R (R Z6790 u4 4) u68 68) u80 80),Z300⟩,⟨(R u27 Z941 27),Z3376,(R (R Z7407 u80 80) u116 116),(R u27 Z941 27)⟩,⟨(R u91 Z1378 91),(R Z4100 u76 76),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z1915 37),(R (R (R Z5990 u4 4) u68 68) u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R u121 Z2933 121),(R (R Z6826 u4 4) u68 68),(R (R Z507 u76 76) u106 106)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3495,(R (R (R Z7836 u110 110) u111 111) u128 128),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z4436 u106 106),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R Z2355 u48 48),(R (R (R Z6716 u4 4) u68 68) u80 80),(R Z2355 u48 48),(R Z2355 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z2644 u99 99) u116 116),(R (R Z6746 u4 4) u68 68),(R u65 Z19 65)⟩,⟨(R u30 Z687 30),(R u121 Z3142 121),(R (R (R (R Z6873 u4 4) u68 68) u110 110) u128 128),(R u30 Z687 30)⟩,⟨(R (R Z1143 u85 85) u94 94),Z3649,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z4708,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z69 65),Z2753,(R (R (R (R Z6774 u4 4) u68 68) u77 77) u111 111),(R u65 Z69 65)⟩,⟨Z883,(R (R Z3260 u111 111) u128 128),(R (R Z7133 u98 98) u116 116),Z883⟩,⟨Z1238,Z3816,Z1238,Z1238⟩,⟨(R u37 Z1882 37),Z5696,(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z2857 u103 103) u120 120),(R (R (R Z6796 u4 4) u68 68) u98 98),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z977 91),Z3385,(R (R Z7476 u80 80) u110 110),(R u91 Z977 91)⟩,⟨(R u91 Z1384 91),Z4296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z1972 37),(R (R (R Z6016 u4 4) u68 68) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u27 Z518 27),(R u121 Z2945 121),(R (R (R (R Z6842 u4 4) u68 68) u98 98) u110 110),(R u27 Z518 27)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z3519,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u30 Z1507 30),Z4472,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2529 121),(R (R (R Z6725 u4 4) u68 68) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z2654 56),(R (R Z6750 u4 4) u68 68),(R u65 Z27 65)⟩,⟨(R (R (R (R Z721 u77 77) u80 80) u94 94) u110 110),(R u121 Z3150 121),(R (R (R (R Z6877 u4 4) u68 68) u111 111) u128 128),(R (R (R (R Z721 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1180,Z3666,Z1180,Z1180⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5000 u76 76),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2800 u102 102) u120 120),(R (R (R (R Z6778 u4 4) u68 68) u77 77) u128 128),(R u65 Z126 65)⟩,⟨Z898,(R u56 Z3273 56),(R (R (R Z7301 u77 77) u80 80) u110 110),Z898⟩,⟨(R (R Z1253 u72 72) u120 120),Z3830,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z1899 101),(R Z5854 u124 124),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R u8 Z361 8),(R u56 Z2866 56),(R (R Z6803 u4 4) u68 68),(R u8 Z361 8)⟩,⟨Z1011,Z3434,(R (R Z7556 u110 110) u128 128),Z1011⟩,⟨(R u91 Z1393 91),Z4328,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2135,(R Z6454 u98 98),Z2135,Z2135⟩⟩,⟨⟨(R Z639 u5 5),(R u121 Z2977 121),(R (R (R Z6846 u4 4) u68 68) u98 98),(R Z639 u5 5)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z3604,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u91 Z1584 91),Z4532,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2557,(R (R Z6729 u4 4) u68 68),Z2557,Z2557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u56 Z2665 56),(R (R (R Z6760 u4 4) u68 68) u116 116),(R u65 Z34 65)⟩,⟨Z733,(R u30 Z3174 30),(R (R Z6881 u4 4) u68 68),Z733⟩,⟨Z1193,Z3743,Z1193,Z1193⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5301,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R Z272 u5 5),Z2806,(R (R (R (R Z6784 u4 4) u68 68) u80 80) u99 99),(R Z272 u5 5)⟩,⟨Z930,Z3325,(R (R (R Z7358 u77 77) u98 98) u116 116),Z930⟩,⟨(R u30 Z1324 30),Z3863,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u37 Z1911 37),(R (R Z5958 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u1 Z411 1),(R u56 Z2874 56),(R (R (R Z6820 u4 4) u68 68) u99 99),(R u1 Z411 1)⟩,⟨(R (R Z1041 u68 68) u116 116),Z3446,(R (R (R Z7755 u98 98) u110 110) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u91 Z1425 91),(R Z4412 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R Z2325 u77 77) u110 110) u111 111),(R Z6696 u116 116),(R (R (R Z2325 u77 77) u110 110) u111 111),(R (R (R Z2325 u77 77) u110 110) u111 111)⟩⟩,⟨⟨(R u30 Z674 30),(R u121 (R u91 Z3038 91) 121),(R (R (R (R Z6852 u4 4) u68 68) u99 99) u116 116),(R u30 Z674 30)⟩,⟨(R u30 Z1110 30),Z3633,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u91 Z1591 91),(R (R Z4612 u106 106) u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R (R Z6733 u4 4) u68 68) u80 80),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2594,(R (R (R Z6743 u4 4) u68 68) u111 111),(R u1 Z16 1)⟩,⟨Z684,(R u121 Z3136 121),(R (R (R (R Z6870 u4 4) u68 68) u110 110) u116 116),Z684⟩,⟨Z1134,Z3642,Z1134,Z1134⟩,⟨Z1606,Z4692,Z1606,Z1606⟩⟩,⟨⟨(R u1 Z45 1),(R u101 Z2729 101),(R (R (R Z6767 u4 4) u68 68) u77 77),(R u1 Z45 1)⟩,⟨(R u8 Z785 8),Z3219,(R (R Z6997 u98 98) u116 116),(R u8 Z785 8)⟩,⟨Z1228,Z3752,Z1228,Z1228⟩,⟨(R Z1788 u36 36),Z5462,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z2853 u103 103) u120 120),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u8 Z308 8)⟩,⟨(R u27 Z945 27),Z3378,(R Z7408 u80 80),(R u27 Z945 27)⟩,⟨(R u91 Z1379 91),(R Z4156 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z1969 37),(R (R (R Z6006 u4 4) u68 68) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R u121 Z2934 121),(R (R Z6827 u4 4) u68 68),(R (R Z508 u76 76) u106 106)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3512,(R (R Z7841 u110 110) u128 128),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1499 u77 77) u85 85),(R Z4460 u124 124),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2398,(R (R Z6719 u4 4) u68 68),Z2398,Z2398⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z2646 u99 99),(R (R (R Z6747 u4 4) u68 68) u128 128),(R u65 Z21 65)⟩,⟨(R u30 Z690 30),(R u121 Z3143 121),(R (R (R (R Z6874 u4 4) u68 68) u111 111) u116 116),(R u30 Z690 30)⟩,⟨Z1148,Z3661,Z1148,Z1148⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z4724 u124 124),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩⟩,⟨⟨Z88,(R u56 Z2766 56),(R (R (R (R Z6775 u4 4) u68 68) u77 77) u116 116),Z88⟩,⟨Z887,(R (R Z3262 u111 111) u128 128),(R (R Z7162 u110 110) u128 128),Z887⟩,⟨(R (R Z1250 u72 72) u120 120),Z3817,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1883 37),Z5741,(R u37 Z1883 37),(R u37 Z1883 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R u56 Z2860 56),(R (R (R Z6800 u4 4) u68 68) u110 110),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z980 91),Z3390,(R (R (R Z7478 u80 80) u110 110) u128 128),(R u91 Z980 91)⟩,⟨(R u91 Z1385 91),(R Z4304 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z1973 37),(R (R Z6018 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u27 Z522 27),Z2946,(R (R (R (R Z6843 u4 4) u68 68) u98 98) u111 111),(R u27 Z522 27)⟩,⟨(R u21 Z1099 21),Z3524,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u30 Z1524 30),(R Z4480 u106 106),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2541,(R (R (R Z6726 u4 4) u68 68) u111 111),Z2541,Z2541⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z2658 56),(R (R Z6752 u4 4) u68 68),(R u65 Z30 65)⟩,⟨Z724,Z3158,(R (R (R Z6878 u4 4) u68 68) u116 116),Z724⟩,⟨Z1181,Z3668,Z1181,Z1181⟩,⟨Z1659,(R Z5045 u76 76),Z1659,Z1659⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z2802 u102 102) u120 120),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨Z906,(R u56 Z3275 56),(R (R Z7310 u77 77) u98 98),Z906⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3854,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1901 101),(R Z5860 u124 124),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u8 Z367 8),(R u56 Z2868 56),(R (R Z6804 u4 4) u68 68),(R u8 Z367 8)⟩,⟨(R Z1014 u4 4),Z3436,(R (R Z7643 u98 98) u99 99),(R Z1014 u4 4)⟩,⟨(R u27 Z1403 27),(R Z4360 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z6456 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R Z642 u5 5),(R u121 Z2979 121),(R (R (R (R Z6847 u4 4) u68 68) u98 98) u128 128),(R Z642 u5 5)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z3613,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u91 Z1585 91),(R Z4544 u124 124),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R (R Z6730 u4 4) u68 68) u128 128),Z2560,Z2560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2700,(R (R Z6761 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z739,(R u30 Z3178 30),(R (R (R Z6882 u4 4) u68 68) u128 128),Z739⟩,⟨(R Z1195 u85 85),Z3745,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5361,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R Z294 u72 72),(R u56 Z2811 56),(R (R (R (R Z6787 u4 4) u68 68) u80 80) u110 110),(R Z294 u72 72)⟩,⟨Z932,Z3326,(R (R Z7359 u77 77) u98 98),Z932⟩,⟨Z1347,Z3864,Z1347,Z1347⟩,⟨(R u37 Z1912 37),(R (R Z5962 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u65 Z434 65),(R u56 Z2877 56),(R (R (R Z6823 u4 4) u68 68) u110 110),(R u65 Z434 65)⟩,⟨(R u21 Z1044 21),Z3447,(R (R (R Z7759 u98 98) u111 111) u116 116),(R u21 Z1044 21)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z4416,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2351 u48 48),(R (R Z6713 u4 4) u68 68),(R Z2351 u48 48),(R Z2351 u48 48)⟩⟩,⟨⟨(R u30 Z679 30),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6853 u4 4) u68 68) u99 99),(R u30 Z679 30)⟩,⟨(R u30 Z1112 30),Z3635,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u91 Z1592 91),(R Z4620 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6734 u4 4) u68 68),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10571 ok10571)
