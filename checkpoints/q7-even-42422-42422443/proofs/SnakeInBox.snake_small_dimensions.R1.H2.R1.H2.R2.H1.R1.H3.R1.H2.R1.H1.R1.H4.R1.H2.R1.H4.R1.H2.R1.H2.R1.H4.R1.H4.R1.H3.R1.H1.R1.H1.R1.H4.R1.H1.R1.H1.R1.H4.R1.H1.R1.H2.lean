import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s40127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 57349) (lf 57349)) (node (lf 122606218076311) (lf 963880284506996808) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810909) (lf 1112473779751305228) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 122055186694156) (lf 1843297) (lf 1843297))) (node (node (lf 9740061028098481635332) (lf 3375433) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 1116985076229275688) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848834) (lf 1112497972765573188) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8523735087) (lf 7231916391796985692180) (lf 8523735087) (lf 8523735087))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122137102) (lf 6862963500321660567580) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262509879316) (lf 9445363544462503018504) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974951) (lf 130852219371546) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 878300893987373086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123072213014) (lf 7084360459103108497438) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 1071931485487497224) (lf 8255168603) (lf 8255168603)) (node (lf 9445881518900173848766) (lf 108864805060676) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 6510092319) (lf 1117010368419266646) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 1153057303689166860) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 8191048001141289992206) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 1135009370343440442) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 108859637760070) (lf 13490512069) (lf 13490512069)) (node (lf 8657707057) (lf 8117459186528457113620) (lf 8657707057) (lf 8657707057))) (node (node (lf 83417800140907063963435012) (lf 92368640958504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715618958) (lf 7822230220953321111580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 7305577260705321746440) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523849851) (lf 891802891542118436) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952629915) (lf 963877533915988008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 9298167911833444024360) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 9445372553860781031436) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 9445804930211334963268) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 1135043458626453624) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575997) (lf 792718204798894106) (lf 8657575997) (lf 8657575997)) (node (lf 15369789605) (lf 1071934784022216718) (lf 15369789605) (lf 15369789605))) (node (node (lf 94568470126724) (lf 3490145) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550791341) (lf 6346382606463792283672) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 974928) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 7231862351899992031258) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 139651064135806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 9298023790048298139676) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 7305649318299359805448) (lf 15101255893) (lf 15101255893)) (node (lf 70926889361469) (lf 107763951239216) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241361941) (lf 878307492130979886) (lf 6241361941) (lf 6241361941)) (node (lf 12953526425) (lf 9371846803936382615596) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 7231862344203410636812) (lf 139103053717661) (lf 139103053717661)) (node (lf 1157564758855778496) (lf 999920069864292432) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 1026906486611935260) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 16577232932) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 9445723835731228196878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837191354310790) (lf 3457393) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11611185293) (lf 8264852999531353325596) (lf 11611185293) (lf 11611185293)) (node (lf 1513262256791076936) (lf 15972810803) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566517) (lf 8117450182627737239578) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 878294296783290396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 9150593952646429409308) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 1071931485487333384) (lf 16711950537) (lf 16711950537)) (node (lf 70927023726687) (lf 140749300564016) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 990878240020267148) (lf 878307492936286266) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738222026805) (lf 9298276029010826690656) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658223678075989245982) (lf 8191237151226128269324) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195149)))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 122606218043535) (lf 1117002671837872200) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 135799081762828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 6493920524759159963662) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9740205152083657170948) (lf 3342667) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419427) (lf 864785696119324716) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 1112510067393658948) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826438324271) (lf 8191147083631627206676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 6862972507520915324956) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 639585917903945736) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 792723699739787300) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 963877533244899358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515671) (lf 8265006123018195828766) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8781641045777941495816) (lf 16846135515) (lf 16846135515)) (node (lf 8658083965) (lf 999906875724660804) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 1297071879068287000) (lf 1035951072684589152) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819325087) (lf 792714901700608020) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 7231862345302922264590) (lf 7181492323) (lf 7181492323))) (node (node (lf 106507) (lf 3539287) (lf 106507) (lf 106507)) (node (lf 10920724719606218129416) (lf 1135012668878323776) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 110514207752328) (lf 13288128563) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007733) (lf 9445624759837960749076) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840616371656237060) (lf 107214464483380) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622121) (lf 9371756723147742019612) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 8781316786604770230280) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833403) (lf 11006509092) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378261) (lf 1144021519011135528) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 666609716033650700) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304359002305) (lf 1071965570347958342) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 55528894308389) (lf 774702708455473176) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695665) (lf 135800021450778) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 8781532962685419290638) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9961593105863866925062) (lf 3359079) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11678351522) (lf 8264916047727113371672) (lf 11678351522) (lf 11678351522)) (node (lf 7449862223) (lf 140746079264848) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7231916395095520575514) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 878296495538143256) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 8265042150715703230492) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101255881) (lf 8781388844198808289288) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658288700) (lf 108863462883376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 1144021519413788718) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 9372080991117006307372) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 7231916387398939181068) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 1071978764487606352) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 783713206245113886) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266882) (lf 12013928496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16980418733) (lf 130851414065166) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316510998665) (lf 3473779) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686309) (lf 9371657643955939688476) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 1153052358504087662) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 891797393983979546) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677893641) (lf 878304192388087836) (lf 1677893641) (lf 1677893641)) (node (lf 33538930286629) (lf 9298185919634883772444) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867253227720) (lf 107761266884616) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 115457138711701987074490430) (lf 1071964470836232252) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080595983) (lf 1035935129162006586) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504365) (lf 639585921863368712) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 891789697402585100) (lf 140202833862863) (lf 140202833862863)) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 999903581552459926) (lf 1008922877850550356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 135799081926668) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 666610815545278478) (lf 6510321745) (lf 6510321745))) (node (node (lf 92918464454789) (lf 3260753) (lf 92918464454789) (lf 92918464454789)) (node (lf 15503515783) (lf 864786795630952494) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 13154312260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139654017630414) (lf 1071938082557100052) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 8264925057125391384604) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 8117206978352254140424) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 990882084149493796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 7084324435803647606824) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 9445732839631948070920) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 120959433146436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 81369229582356) (lf 17114325151) (lf 17114325151)) (node (lf 1035953273856082082) (lf 7305703364793423233038) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716168319113) (lf 1117002668415320136) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 1071965574978715718) (lf 1695939) (lf 1695939)) (node (lf 811091) (lf 1071938082557263892) (lf 811091) (lf 811091))) (node (node (lf 99516339658901) (lf 109964250185800) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477613) (lf 8412553052910864777244) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856248573974) (lf 693629114774667272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 122056797306916) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 900827139401121836) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825541145) (lf 7084387488397454164012) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 9445399575458545303564) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224751841) (lf 8781641079862801956934) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 783712106733486108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922736) (lf 90165322604580) (lf 140750441922736) (lf 140750441922736)) (node (lf 13208400242012121219110) (lf 9445624756539425865742) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 96217938927759) (lf 3506535) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 14764925020) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 96767358402586) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912512144) (lf 8265096193911231774748) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430052505) (lf 792708306576998408) (lf 14430052505) (lf 14430052505)) (node (lf 141304224768221) (lf 11811815472) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86322065875085) (lf 954870335466537012) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751533025091634) (lf 9371810779537410097204) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690001951) (lf 8191147079233580695564) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 122060555403356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 774711504548495400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 135802839924796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2064556) (lf 693635711844433940) (lf 2064556) (lf 2064556))) (node (node (lf 96766755192972) (lf 3375481) (lf 96766755192972) (lf 96766755192972)) (node (lf 26941189316623) (lf 7084306414808068325404) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 5682227753418909384712) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 990876586591518746) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568007182266614972436) (lf 9372080982320913285148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253129368) (lf 8117459179931387346952) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304358887647) (lf 14764703804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112399) (lf 963877535526600768) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860077) (lf 9127223304) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 990868890010124300) (lf 140202699579551) (lf 140202699579551)) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 4362330141) (lf 1135023667417153620) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 12013633548) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 9445399576558056931342) (lf 15101321437) (lf 15101321437))) (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663433) (lf 900818891184865332) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 1153029265336860723) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712428351662) (lf 107762072190996) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46731190542357) (lf 107212585435160) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 9371729701549977747484) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 9445372551661757775880) (lf 16443416773) (lf 16443416773)) (node (lf 16712114361) (lf 8191237164420267802660) (lf 16712114361) (lf 16712114361))) (node (node (lf 102815008776339) (lf 878307491728326696) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 7084387486198430908456) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 7231763265011608305676) (lf 1810525) (lf 1810525)) (node (lf 70926889590881) (lf 8781650085962545086532) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1144039662764933220) (lf 15235063971) (lf 15235063971)) (node (lf 35738222010417) (lf 9932529684) (lf 35738222010417) (lf 35738222010417)) (node (lf 1603345245797105732) (lf 8781442890692871716878) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293082253) (lf 3211615) (lf 95118293082253) (lf 95118293082253)) (node (lf 792726454291169416) (lf 1117015862554853472) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 122057803939920) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 122055723565076) (lf 2007251) (lf 2007251))) (node (node (lf 117110136348821) (lf 125357412974692) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 7822284264148849655836) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 8781343808202534502408) (lf 14967038103) (lf 14967038103)) (node (lf 16846119099) (lf 7305793455477668479024) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 1035935128222482476) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 9371810775139363586092) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 8117261023746805940236) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157564759124410592) (lf 9445732873716808532038) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 900805697045331996) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 999897534573559844) (lf 581699) (lf 581699)) (node (lf 1108016365720846534) (lf 1071934784022380558) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 783713206245908614) (lf 3285391) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538124849165) (lf 7084261378811794538524) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 14899142750) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 10335256602) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 9371900838335818137628) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 882780298319200264) (lf 15101239449) (lf 15101239449)) (node (lf 17249050845) (lf 8781641067768174051376) (lf 17249050845) (lf 17249050845))) (node (node (lf 86321998758028) (lf 1035935128759353396) (lf 86321998758028) (lf 86321998758028)) (node (lf 16845889723) (lf 9150593972437638709312) (lf 16845889723) (lf 16845889723)) (node (lf 105784551419033653416149022) (lf 990868890009960460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 130856782774366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 900812294115098664) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 491571) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735147) (lf 7231862348601457147924) (lf 8523735147) (lf 8523735147))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 61027123585039) (lf 9150341751067296202780) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995625029) (lf 8117197971152999383048) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547829) (lf 1153006175592775706) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 1116999920441557020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296319140) (lf 7084324430306089467934) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869907) (lf 9445624753240890982408) (lf 6241869907) (lf 6241869907)) (node (lf 140203773386943) (lf 17180917820) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 1116999922857476160) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 806222408020246540) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 1152998479011381260) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178773))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 806234502648332300) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690051153) (lf 9445732841830971326476) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9740205143286557491204) (lf 3457353) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 783720902826508332) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 107764152664132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 7305703368091958116372) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 7084324429206577840156) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 5460875831733246869512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974935) (lf 140747824168986) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 1515699) (lf 9297969747952281223198) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 1152996279988125704) (lf 6376087579) (lf 6376087579)) (node (lf 9408965512754617893054) (lf 8781541999571487998020) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 4362313753) (lf 1135024766928781398) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 806234502782550030) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 84671925010446) (lf 1859683) (lf 1859683))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920688686960707141640) (lf 900825488254632000) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 110514274869385) (lf 135802974240838) (lf 110514274869385) (lf 110514274869385)) (node (lf 202318730346576) (lf 8191246162823429537812) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 83418980732527781374738436) (lf 107213659177000) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 666607517010395144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 108862657576996) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983818403986) (lf 1026927928699289640) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543157) (lf 9371954888128416448552) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 5682263784414951669772) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 990900775847329862) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 55528357404707) (lf 1144050657881211000) (lf 55528357404707) (lf 55528357404707)) (node (lf 8657575985) (lf 891797393312735258) (lf 8657575985) (lf 8657575985)) (node (lf 16443547845) (lf 7305793436785970806798) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 12550774947) (lf 6641530511643681980440) (lf 12550774947) (lf 12550774947)) (node (lf 6375989319) (lf 2023504) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 738675006653104154) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 878287699444989976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 9371810766343270563868) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150857) (lf 738665111048454152) (lf 14430150857) (lf 14430150857)) (node (lf 68727329235005) (lf 8781532981377116962864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4093878285) (lf 900827139535339566) (lf 4093878285) (lf 4093878285)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 738667310071709708) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1157563659344150720) (lf 14764703824) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 125905692598437) (lf 1116978479159509020) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 1071955128611618852) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 122055320911886) (lf 7449960547) (lf 7449960547))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 1417381) (lf 8412426952121298173980) (lf 1417381) (lf 1417381)) (node (lf 5839167571) (lf 15973376110) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 107762474844186) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 878296495806578716) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 9298167905236374257692) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 882780299124572168) (lf 15101141145) (lf 15101141145)) (node (lf 69826438225983) (lf 891820483057057852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120956816359564) (lf 900827140340645946) (lf 120956816359564) (lf 120956816359564)) (node (lf 35738222026797) (lf 9372063005305799114848) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 107761535320076) (lf 140202833862875) (lf 140202833862875)) (lf 3244301)))) (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 122608365592719) (lf 1135017070347386952) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 891811141905858572) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 666610814203101198) (lf 6510338129) (lf 6510338129))) (node (node (lf 84122371432583) (lf 3178833) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503515811) (lf 900814493138354220) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1112511166905303108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438291503) (lf 96766955749396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 97318524477583) (lf 7084333436405832597532) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916693) (lf 7231763262812585050120) (lf 14295916693) (lf 14295916693)) (node (lf 2023639) (lf 8117360116132747804708) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897477251082) (lf 1008913529518686238) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023609) (lf 8412580075608140677150) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 9445723832432693313544) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841377) (lf 13153992772) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 873787397950718084) (lf 3375401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1297089471254331416) (lf 1117015865977405536) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114325179) (lf 792714906264010772) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 738668409583337486) (lf 15504023779) (lf 15504023779))) (node (node (lf 122891) (lf 3178845) (lf 122891) (lf 122891)) (node (lf 92919941079177) (lf 1008916277358231624) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 13289021510) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 990873288056635412) (lf 1007715) (lf 1007715))) (node (node (lf 99516071190675) (lf 107214867136570) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719401) (lf 7084387479601361141788) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672326) (lf 9445399573259522048008) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255266875) (lf 1071946878650286116) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378253) (lf 878300894926897196) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 8117234002149041668108) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358969569) (lf 1153030364848586822) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 711654512695427100) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624272048) (lf 10335182874) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 9445615749340171108366) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598986) (lf 3408231) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674284) (lf 9150395792063801491480) (lf 12483674284) (lf 12483674284)) (node (lf 6375989263) (lf 140754065293392) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 7305703371390492999706) (lf 1859795) (lf 1859795))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 9150485866255372320796) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950551) (lf 9445471630853560107016) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227422780) (lf 8781541988576371720240) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237020685) (lf 878304193998700596) (lf 51129237020685) (lf 51129237020685)) (node (lf 9150449853405299277976) (lf 9371954891426951331886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471708) (lf 7305703363693911605260) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3252619) (lf 15972810832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 810734804009386014) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868501719538221060) (lf 11812134960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2064612) (lf 140747018862606) (lf 2064612) (lf 2064612))) (node (node (lf 792713258540826760) (lf 3506547) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686285) (lf 6420223628153316507676) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 1153057310265835630) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 108861986488346) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 878307490923020316) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 9371972895929856196636) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008923978503880856) (lf 8781532959386884407304) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358985967) (lf 990900775847247932) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6375596059) (lf 1135014320964337722) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504349) (lf 1112497968739041288) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025097375) (lf 108861046964236) (lf 123710025097375) (lf 123710025097375)) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 999903581552459918) (lf 1026937276360065108) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 990890333708189708) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 8191020979543525720078) (lf 8657838173) (lf 8657838173))) (node (node (lf 110512261111941) (lf 3342673) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 900815592649981998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 16577495108) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 7305793440084505690132) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745419407) (lf 8412499009715336232988) (lf 11745419407) (lf 11745419407)) (node (lf 14832804037) (lf 8190993954647226564616) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264583224) (lf 11006345252) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 120407194837147) (lf 1144021518340046878) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 7379472340983537303592) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 130851011411976) (lf 14698569883) (lf 14698569883)) (node (lf 8658083937) (lf 8781641078763290329156) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 2483101701) (lf 2483101701)) (node (lf 10699552943005363372067) (lf 1035953271707844708) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 98416223453204) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 792711605111881742) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3293533) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716705222793) (lf 1144024266179592264) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794255) (lf 1153057307581481030) (lf 1794255) (lf 1794255)) (node (lf 111830139851395718072385586) (lf 1153002877057892372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525703317) (lf 116561319952468) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477609) (lf 9150422815860589019164) (lf 4362477609) (lf 4362477609)) (node (lf 14967038163) (lf 8117261021547782684680) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 130852890460196) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 954870334929666092) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639529) (lf 9371783753541599313964) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 693631312455745548) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224751809) (lf 9445723866517553774662) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 810733704497758236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231119024) (lf 98417297195044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400242012120989734) (lf 990869989521752078) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350181) (lf 6420178592157042720796) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893165199) (lf 16577691740) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 8781442897289941483546) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 864788446778294416) (lf 8412670146501176623132) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711868569) (lf 8117360100739585015816) (lf 16711868569) (lf 16711868569)) (node (lf 16980599005) (lf 1071953475720052784) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572230805) (lf 963877534721294388) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 9371954894725486215220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 96766418878476) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 8781650099156684619868) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 783718703803252776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404162) (lf 108856349261875) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16913301676) (lf 8117261028144852451348) (lf 16913301676) (lf 16913301676))) (node (node (lf 96766755192968) (lf 3408249) (lf 96766755192968) (lf 96766755192968)) (node (lf 34637904994319) (lf 7379454319987958022172) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 630578718649188360) (lf 14698569875) (lf 14698569875)) (node (lf 16980549845) (lf 999883785980477466) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 1008913529384468508) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 6346436652957855711262) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 8191246156226359771144) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304358887615) (lf 1071977664975962172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596047) (lf 1008913531800387648) (lf 6375596047) (lf 6375596047)) (node (lf 35738221977645) (lf 12013600776) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699514015) (lf 999876089399083020) (lf 140202699514015) (lf 140202699514015)) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 6509813789) (lf 1144030866671910996) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 9396215820) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 6493947546356924235790) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 1135006071808557108) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 1153029265337278532) (lf 44535120437257) (lf 44535120437257)) (node (lf 8657952849) (lf 8781532965983954173972) (lf 8657952849) (lf 8657952849))) (node (node (lf 46732801155093) (lf 85771571191836) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452239) (lf 6862999529118679597084) (lf 16040452239) (lf 16040452239)) (node (lf 14295802005) (lf 6493920521460625080328) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 107763145932836) (lf 17249018041) (lf 17249018041))) (node (node (lf 120409073901723) (lf 900812289282998283) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023591) (lf 8265006128515753967656) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 639588118269378572) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 9445732872617296904260) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 1117019164512288870) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 16577101844) (lf 4362575929) (lf 4362575929)) (node (lf 1603345245797105700) (lf 882783596854083598) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 85771571798148) (lf 3277151) (lf 85771571798148) (lf 85771571798148)) (node (lf 828755251310133384) (lf 1144037460319125600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465223) (lf 135804584968272) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 9445732846229017837588) (lf 2007219) (lf 2007219))) (node (node (lf 6641530511650192507012) (lf 126456924602470) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 8265006121918684200988) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430036119) (lf 9445426594857286320136) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663316666) (lf 882802289357127728) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51131384569883) (lf 1116999921515298860) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 7822320301741961707564) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 8191048000041778364428) (lf 139103322218709) (lf 139103322218709)) (node (lf 1157564759124410560) (lf 130855172161606) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130211) (lf 954848892573876252) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 11006271524) (lf 680003) (lf 680003)) (node (lf 1108016365720846502) (lf 1152999578523009038) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927828394321764486) (lf 3375473) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686309) (lf 7379409283991684235292) (lf 11879686309) (lf 11879686309)) (node (lf 1071978770998018190) (lf 16577708126) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131061) (lf 1071941381091983386) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 891787497708158984) (lf 16711852233) (lf 16711852233)) (node (lf 16980549853) (lf 122057602613296) (lf 16980549853) (lf 16980549853))) (node (node (lf 990878240020267148) (lf 1116999922052169780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 138001528610971) (lf 9298167925027583557696) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424664186910) (lf 9395732492) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3293449) (lf 140752387571806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 963862688898400296) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276495052932) (lf 1466428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 7305649324896429572116) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 11142112670088899641358) (lf 9297915703657241051164) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 64327672045637) (lf 8190984947447971807240) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443416757) (lf 120956614574106) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 10268876937) (lf 10268876937)) (node (lf 1098979476296319124) (lf 8264916051025648255006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255152219) (lf 990866690986868744) (lf 8255152219) (lf 8255152219)) (node (lf 9445881521099734106334) (lf 891820483728162884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52228882882575) (lf 1135014321366990912) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 806225706555179020) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 120955675049996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 792710503654096908) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 130851279847436) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 9740205152082650513412) (lf 3162443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342766215) (lf 810742500590780460) (lf 11342766215) (lf 11342766215)) (node (lf 98531217785703672605851654) (lf 107760126132292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 792714903646765076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 7822194192156302082076) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 5682236760618164142088) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2040055) (lf 7231916400593078714404) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 900827138461597726) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 7379562407478526738462) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 8191345235418162102280) (lf 14967087323) (lf 14967087323)) (node (lf 2105473) (lf 9445624786226239815748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 6509797401) (lf 1144031966183538774) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 9529876494) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 8781343811501069385742) (lf 6913040483) (lf 6913040483))) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920724715757726105608) (lf 1008911879311720512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 1112510067527876678) (lf 13490512009) (lf 13490512009)) (node (lf 202318730346544) (lf 108861583835156) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 83418980840616371656237074) (lf 107213927612460) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 26941189365801) (lf 8486313007608072929308) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 8191020976244990836744) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 990882084149657636) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983952621714) (lf 1116999921246863400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 7084333445201925619756) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 6493920523659648335884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304359002361) (lf 999907975236288582) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 84667764465690) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 882783597659455502) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3391845) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550791331) (lf 7084252369413516525592) (lf 12550791331) (lf 12550791331)) (node (lf 7449731143) (lf 130853897093200) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 8191093043734633545754) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 878288798956634136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 7822320292945868685340) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711868629) (lf 8191093033839028895752) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227619420) (lf 891809488611885104) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6241361933) (lf 1035935128356700206) (lf 6241361933) (lf 6241361933)) (node (lf 12416524441) (lf 9371954890327439704108) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 90169349013516) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 1071977664975962192) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 1134992877669023772) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 135801497845808) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 8781650056275731136526) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316511015053) (lf 3359091) (lf 97316511015053) (lf 97316511015053)) (node (lf 1417357) (lf 9150296715071022415900) (lf 1417357) (lf 1417357)) (node (lf 6107619411) (lf 16577839214) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 8781532969282489057306) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 878297595318222876) (lf 1677910037) (lf 1677910037)) (node (lf 1466515) (lf 9371954881531346681884) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 8117450172732132589576) (lf 16711950489) (lf 16711950489)) (node (lf 115457138711704186634747966) (lf 990899676335603772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 9372081019704308629600) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 8781532961585907662860) (lf 140202833862871) (lf 140202833862871)) (lf 3260685)))) (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592315) (lf 1112497969007476748) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 7231790287708884205582) (lf 8657838175) (lf 8657838175))) (node (node (lf 92918464454791) (lf 3211601) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745419399) (lf 1008900884195442732) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 13153894451) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 891794094777925652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 7822203199355556839452) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330785989) (lf 7305550239107557474312) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 96768029491236) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 1026927928028200990) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564851) (lf 9371954882630858309662) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 122054918258696) (lf 14967070931) (lf 14967070931)) (node (lf 8658083961) (lf 1071964470836330564) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 1297089473536049180) (lf 1135030264486920288) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819226783) (lf 891794094777851924) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 90169483231246) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3195229) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 1026930675867746376) (lf 97318121824393) (lf 97318121824393)) (node (lf 647179) (lf 13288529990) (lf 647179) (lf 647179)) (node (lf 1007699) (lf 999880487445594132) (lf 1007699) (lf 1007699))) (node (node (lf 99516339626131) (lf 107215269789760) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477615) (lf 7822257242551085383708) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 693629113432489992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 1153011673150914596) (lf 8255135803) (lf 8255135803))) (node (node (lf 4093878299) (lf 878304193461829676) (lf 4093878299) (lf 4093878299)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 81373255860236) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358969537) (lf 8191345269503022563398) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 756690508969213980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231119024) (lf 16577151002) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808365639) (lf 108861181181966) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044522893318) (lf 3424615) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483657890) (lf 9371954879332323426328) (lf 12483657890) (lf 12483657890)) (node (lf 7449731087) (lf 14764703795) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 792718202181648410) (lf 1859763) (lf 1859763))) (node (node (lf 5838659603) (lf 878307490654584856) (lf 5838659603) (lf 5838659603)) (node (lf 797232803100295312) (lf 9298059818845317169180) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101255833) (lf 7231916385199915925512) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025498824769596) (lf 990888681219424304) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569877) (lf 878307492533633076) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 792710505600253964) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 17180917840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 864777999537930270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 16577331248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16913301676) (lf 6493947549655459119124) (lf 16913301676) (lf 16913301676))) (node (node (lf 79724123619464) (lf 3539315) (lf 79724123619464) (lf 79724123619464)) (node (lf 11611185293) (lf 6641584557038233780252) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 5239505895649074839560) (lf 14295916691) (lf 14295916691)) (node (lf 16712114389) (lf 8781541976481743814682) (lf 16712114389) (lf 16712114389))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593337380) (lf 9298275991627431346204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 9445615746041636225032) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358985951) (lf 13288128572) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080563215) (lf 900827140743299136) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 74772159815688) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 8781541968785162420236) (lf 140202833862815) (lf 140202833862815)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552427150) (lf 1035944475614822484) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 1112510063635562508) (lf 4228341807) (lf 4228341807)) (node (lf 8657838161) (lf 81373390077966) (lf 8657838161) (lf 8657838161))) (node (node (lf 92919001391241) (lf 3375445) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 837768496401563700) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1071964475467087940) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 882786896194338836) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 9150368772665060474908) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 78074452492296) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623416) (lf 7305793448880598712356) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 102814874558611) (lf 878296496611885096) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 8486276985408123666472) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 140746616209416) (lf 16846119067) (lf 16846119067)) (node (lf 8658083905) (lf 9445723865418042146884) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 1117018065000661092) (lf 11208532131) (lf 11208532131)) (node (lf 4362592317) (lf 81371847065620) (lf 4362592317) (lf 4362592317)) (node (lf 55531981545509) (lf 8117360104038119899150) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1206988891270258698) (lf 3342685) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6789194545579406164104) (lf 1008923973939626070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794243) (lf 120958292295760) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 120956211920916) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 117660831580246) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681343016) (lf 9297996768450533867548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134471) (lf 8191047997842755108872) (lf 14430134471) (lf 14430134471)) (node (lf 17114816731) (lf 140748495257636) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069845) (lf 963877534184423468) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639513) (lf 7379562415175108132908) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 7231817308207136849932) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224555201) (lf 122059079008326) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 837755302262030364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441873584) (lf 90167940087844) (lf 140750441873584) (lf 140750441873584)) (node (lf 131407143526599) (lf 999877188910710798) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 113811198713999) (lf 3359083) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941055082509) (lf 6641539521041959993372) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1071977669606621276) (lf 16040845519) (lf 16040845519)) (node (lf 8389599349) (lf 882790193923850266) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 1026927927625547800) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 96766150443016) (lf 15101239497) (lf 15101239497)) (node (lf 17249050869) (lf 8191345257408394657840) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506572230797) (lf 1008913530995081268) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751532957909018) (lf 9371954898024021098554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 8781442889593360089100) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 130856648556636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 837761899331797032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 5369200691) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1957999) (lf 84672327663636) (lf 1957999) (lf 1957999))) (node (node (lf 96766755176584) (lf 3424633) (lf 96766755176584) (lf 96766755176584)) (node (lf 61026184060943) (lf 7822176177757792567324) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 10335420442) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1026927927893983260) (lf 10268893333) (lf 10268893333)) (node (lf 134702322458773) (lf 6420241643651337650206) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 14898937916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375858207) (lf 1026927930309902400) (lf 6375858207) (lf 6375858207)) (node (lf 35738221977629) (lf 16577003528) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 9395896332) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3326241) (lf 1597573) (lf 1597573)) (node (lf 4362330137) (lf 1008923977362178134) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 16577036300) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 693632411967373326) (lf 17248821471) (lf 17248821471))) (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 864793392700719162) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477220814650114056) (lf 108857020432435) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8657952817) (lf 9445615752638705991700) (lf 8657952817) (lf 8657952817))) (node (node (lf 46731190509573) (lf 107212853870620) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 666607515668217864) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 8781532974780047196196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 837756402579759250) (lf 900827139132686376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023575) (lf 8265096200508301541416) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 78074720927756) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067521) (lf 130855037943876) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 2483200005) (lf 2483200005)) (node (lf 1859747) (lf 1135033563021803622) (lf 1859747) (lf 1859747)) (node (lf 4362575921) (lf 1112519959777230868) (lf 4362575921) (lf 4362575921)) (node (lf 13134604253569890156580) (lf 990869989521588238) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 94567664820356) (lf 3318163) (lf 94567664820356) (lf 94567664820356)) (node (lf 828759099802173576) (lf 1144050654458658936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6376005711) (lf 655411) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 130851816718356) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 136352529252472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524493969) (lf 8412580074508629049372) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976631495) (lf 6493992579054663139336) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 8117450194722365145136) (lf 2072701) (lf 2072701))) (node (node (lf 1946329101) (lf 1135014320024813612) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 8265042159511796252716) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 84671790792716) (lf 123709890928797) (lf 123709890928797)) (node (lf 9482770506747171569856) (lf 140750776959046) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499043) (lf 963856091828633628) (lf 99517413499043) (lf 99517413499043)) (node (lf 1614019) (lf 12013830180) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 120955809267726) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837190414786694) (lf 3408241) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 6510223439) (lf 1071978769118249054) (lf 6510223439) (lf 6510223439)) (node (lf 8389566565) (lf 7305793443383040573466) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 9371909845535072895004) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 990866690986704904) (lf 14295834777) (lf 14295834777)) (node (lf 1153060609606975708) (lf 8781650074967428808752) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120956816408724) (lf 1135014320561684532) (lf 120956816408724) (lf 120956816408724)) (node (lf 16845856923) (lf 9371954901322555981888) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 1071933684510588940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 9445804944504986124382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 1008898685172187176) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 974908) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 738671708118220820) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567662002214) (lf 9371702679952213475356) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995510293) (lf 76974940848136) (lf 51132995510293) (lf 51132995510293)) (node (lf 991351) (lf 122056126218266) (lf 991351) (lf 991351))) (node (node (lf 12416393365) (lf 1144021518205829148) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 9371720695450234617886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869851) (lf 999873890375827464) (lf 6241869851) (lf 6241869851)) (node (lf 9445881521099734106302) (lf 8117459212916736180292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52231030431759) (lf 1144021520621748288) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 1112470481216372748) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 8781641047976964751372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227925))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 122608365592731) (lf 1035937878545055816) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714816837451367415836) (lf 792710508217499660) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510338141) (lf 140746884644876) (lf 6510338141) (lf 6510338141))) (node (node (lf 9740205152083657170950) (lf 3195211) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 837764098355052588) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768159698950) (lf 135802840023108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 8117360107336654782484) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 11879702671) (lf 9371720694350722990108) (lf 11879702671) (lf 11879702671)) (node (lf 14832804051) (lf 6493893499862860808200) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 7305703376888051138596) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 954870333990141982) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515687) (lf 7822284265248361283614) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 120955406614536) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841401) (lf 990899676335702084) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 6510092313) (lf 1026943873429831776) (lf 6510092313) (lf 6510092313)) (node (lf 12819325103) (lf 16577052686) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 9445426598155821203470) (lf 7181475939) (lf 7181475939))) (node (node (lf 7379454317793767399556) (lf 3490135) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920724719606218145800) (lf 1026926277821235264) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 1112511167039520838) (lf 13490495625) (lf 13490495625)) (node (lf 202318730100784) (lf 8781541973183208931348) (lf 202318730100784) (lf 202318730100784))) (node (node (lf 83418980840616371454885892) (lf 107214061830190) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719405) (lf 9297969746852769595420) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523833451) (lf 999889283538616356) (lf 8523833451) (lf 8523833451))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 7379481350381815316524) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 666609714691473420) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304359002337) (lf 13288210502) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 702645114417414168) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 98416626106394) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 107761669537806) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067773902854) (lf 3457381) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 102266259734690) (lf 7379472332187444281368) (lf 102266259734690) (lf 102266259734690)) (node (lf 5302181903) (lf 135805658841168) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 878294296514854936) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 7896107269240841109532) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150809) (lf 90169080578056) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025499227619388) (lf 8117459201921619902512) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6241624093) (lf 1135014320159031342) (lf 6241624093) (lf 6241624093)) (node (lf 16711622825) (lf 9372062976718496792620) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 9445471633052583362572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 14898937936) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130181) (lf 1144000076923781148) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 11811577904) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630370142700265570) (lf 9445732842930482954254) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 97316511015049) (lf 3391859) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390243469) (lf 9297870667660967264284) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 17181892736) (lf 5839151123) (lf 5839151123)) (node (lf 7852433461) (lf 9445615755937240875034) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910025) (lf 878300893853155356) (lf 1677910025) (lf 1677910025)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 8191237149027105013768) (lf 16711753881) (lf 16711753881)) (node (lf 115457138711704186634616894) (lf 13153894460) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080595991) (lf 1026927929907249210) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311931) (lf 135802974158899) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 9445615748240659480588) (lf 123710025162911) (lf 123710025162911)) (lf 3293453)))) (node (node (node (node (lf 155659) (lf 3195163) (lf 155659) (lf 155659)) (node (lf 999886538786652302) (lf 963886881576763476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 98415686582284) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 7305577264003856629774) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 110512261111943) (lf 3244369) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503581351) (lf 1116987275252531244) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 13154803780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773255855) (lf 9932603412) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 7895990175650529263644) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 639585919246123016) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623476) (lf 882795691481989156) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 87421711769747) (lf 1116999920575774750) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466535) (lf 6641602578033813061672) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 8781650052977196253192) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 1153029265336959044) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 872488965) (lf 3424553) (lf 872488965) (lf 872488965)) (node (lf 1297089473536032792) (lf 1144037459110920203) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325167) (lf 1112497969544347668) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 7231916388498450808846) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 1035937875122503752) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519692063621130) (lf 16577511494) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007667) (lf 9932767252) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670547) (lf 109960827043851) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703017) (lf 8264979100320919928860) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419007622332438) (lf 7305604282303086018568) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 120957285662756) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361947) (lf 878307491996762156) (lf 6241361947) (lf 6241361947)) (node (lf 8120705081) (lf 9371756731943835041836) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 8781316788803793485836) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304358772929) (lf 120959567364166) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 774704907478728732) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 891811143516471332) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 8781541969884674048014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 96216999387271) (lf 3457383) (lf 96216999387271) (lf 96216999387271)) (node (lf 12483674274) (lf 6198817663272125448220) (lf 12483674274) (lf 12483674274)) (node (lf 14966972615) (lf 14765416540) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8117360110635189665818) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 900827138058944536) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544912) (lf 9371846795140289593372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711868617) (lf 7305703361494888349704) (lf 16711868617) (lf 16711868617)) (node (lf 17249050875) (lf 999895880608383024) (lf 17249050875) (lf 17249050875))) (node (node (lf 51131384569869) (lf 900827139937992756) (lf 51131384569869) (lf 51131384569869)) (node (lf 67624059232283) (lf 8265006135112823734324) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825498701911) (lf 8117360102938608271372) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 1153052355081388112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 900806796556959774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 107764152565820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1867948) (lf 7305604288900155785236) (lf 1867948) (lf 1867948))) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 9445624763136495632410) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410057) (lf 954870333855924252) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337364) (lf 9372062967922403770396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117010369560772760) (lf 891787498379329544) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304358985919) (lf 655420) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6375596055) (lf 954870336271843392) (lf 6375596055) (lf 6375596055)) (node (lf 33539064438813) (lf 135798813491208) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 9445624755439914237964) (lf 140202699612319) (lf 140202699612319)) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 2080612377) (lf 1117009268907638868) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 9395658764) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450695248) (lf 8781316789903305113614) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 110511187435657) (lf 3391829) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 864790094165835828) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1112519962998456388) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017433774) (lf 8117450179329202356244) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 29139004497941) (lf 126456924258315) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226767) (lf 9297942725255005323292) (lf 12819226767) (lf 12819226767)) (node (lf 14832803989) (lf 8781289765007005958152) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 882795692287361060) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073885339) (lf 878300894658461736) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 7084360464600666636328) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 9445804897225986129928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 122058944790596) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 1135032463510175844) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 135799618797588) (lf 4362592305) (lf 4362592305)) (node (lf 64328208785445) (lf 96766553096206) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887652997285959254020) (lf 3162463) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828759099802173604) (lf 1035951069262037088) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14631420098) (lf 135804450734160) (lf 14631420098) (lf 14631420098)) (node (lf 2056437) (lf 8781641052375011262484) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 123158389719136) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 9371783744745506291740) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038151) (lf 84671522357256) (lf 14967038151) (lf 14967038151)) (node (lf 17114816699) (lf 11811651632) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537051025421) (lf 1026927928967725100) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 693631313797922828) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303956119745) (lf 8781650087062056714310) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044227608580) (lf 864776900026302492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 565315) (lf 135800692539428) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 9530114062) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198828687) (lf 3441003) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538393350157) (lf 6862900449926877265948) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972559) (lf 14898937907) (lf 14966972559) (lf 14966972559)) (node (lf 8121131109) (lf 990876586591354906) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 1035935126880305176) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9298113862040845713436) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 8781442887394336833544) (lf 16711950549) (lf 16711950549)) (node (lf 141304224719069) (lf 120958090969136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 1026927929504596020) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325083) (lf 8412724209487914467392) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664186958) (lf 891789696731414540) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227913) (lf 140752253354076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 864783497096069160) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026930679425286276) (lf 135804450734140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960551) (lf 738671706776043540) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 8264898035527627112476) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 630578719991365640) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 1071941381092147226) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 1035935127148740636) (lf 10268893321) (lf 10268893321)) (node (lf 828761849185206420) (lf 6641602572536254922782) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376104027) (lf 8781541966586139164680) (lf 6376104027) (lf 6376104027)) (node (lf 140204578824415) (lf 15972810812) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882915351) (lf 1035935129564659776) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 1153057303420731400) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 1071933684510752780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522835)))) (node (node (node (node (lf 1204359) (lf 3391779) (lf 1204359) (lf 1204359)) (node (lf 6509813785) (lf 1035945575126450262) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 1071955127001006092) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 693632413309550606) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 900822189719748666) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477224663142137864) (lf 108863664291910) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449747505) (lf 891794095449096212) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801187861) (lf 107212988088350) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458745999) (lf 7379508363183486566428) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330671253) (lf 7231790284410349322248) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 9445615761434799013924) (lf 2056315) (lf 2056315))) (node (node (lf 981871590655615122) (lf 954870334661230632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361316282518) (lf 9298113868637915480104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 8781289767206029213708) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 140750642741316) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 738675004706947098) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789637) (lf 9529950222) (lf 15369789637) (lf 15369789637))) (node (node (lf 94568470151309) (lf 3342687) (lf 94568470151309) (lf 94568470151309)) (node (lf 828759099802157192) (lf 6198808653873847435288) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449747535) (lf 1466448) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 140747421515796) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 138551552508028) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783057) (lf 9150449837458353291292) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798001593970114710) (lf 7231862342004387381256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731888189) (lf 8191237171017337569328) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 4093878293) (lf 878300895061114926) (lf 4093878293) (lf 4093878293)) (node (lf 12953526441) (lf 8486403088396713525292) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 738667308729532428) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157564759124213952) (lf 9445804931310846591046) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436579) (lf 1008892088102420508) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 11006828580) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 8781641049076476379150) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354318991) (lf 3441009) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450157) (lf 7895918118056491204636) (lf 1450157) (lf 1450157)) (node (lf 6510223433) (lf 1112519964743286878) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 882790194729222170) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 878288799225069596) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 8412724189696705167388) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 9127297032) (lf 16711852185) (lf 16711852185)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087))) (node (node (lf 120956816408716) (lf 1144021519816441908) (lf 120956816408716) (lf 120956816408716)) (node (lf 1126004372998078618) (lf 9372062987713613070400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424395685918) (lf 882782498147827724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 140753461313646) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 1026913083681701928) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 2023484) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 11142328850567662002190) (lf 6641602571436743295004) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12544308438262509879364) (lf 8781280757807751200776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040503) (lf 9445732849527552720922) (lf 1040503) (lf 1040503))) (node (node (lf 12416393353) (lf 878296495940796446) (lf 12416393353) (lf 12416393353)) (node (lf 1098977826827436180) (lf 6862999530218191224862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087635) (lf 9127460872) (lf 6376087635) (lf 6376087635)) (node (lf 9445881521099733975230) (lf 8191246189211708604484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 806229005090111500) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 9445723834631716569100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p40127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c0a0517385c245c611b82cc919b23dc466516f89d21b4288cc619223145b630c85c691cf239c359516b809607440828142a2d3008413851438636450a8b3c1ad1b6d45960d681bf1ce1458e46c87d8a2c3008c25b515fa2362232884c1dd01751fee1029108811324043fd408781120004043515d872a112a8adc4310efd45661e68402a2af1f9488e822ea2ab049c3fec8ef0ff9203640688ff10d9228e47b88a2a2a7118c25b51518452453e40688ff102d453603480e301b9452e18d8696a22b1dc488a514980d2010c07180a0a28f187c2e3481d90c620728a2c43d0459450e167802101c145061db844aa27f117402484a708ed3ede4728fa909923e92472c4bf097a3eda44bc8e5112d44f607c8120a277163c25b513982c604f289bc3cd059906862c881a0a26b1dc434b511f809a447a899c4b72263118c368512f8b0a12da896c2e120ad44ae11b82c6a25308dc136485d92022172893c3c10895449630285a8a2470efc22650c586e60502256c4ad0956431288bc04d046e445a42fc8d910bd1fa643187e8a243144c2e2511f85c2030288ec8d91035446e48088aca233145c2e2511785c209b288ac61d0bf5444e03480f4a2230c6c82b510f80d2038c06d510d829e227a885c1051731442608291078b22067a882c02f0165440e38587070be94406105842f01c143fe11b802a8d9b0e3c366865aa1fb02c43ef87e111fe240440687d50312002404250fb8622037287cc02f010943de0d58fe101f242fa409c8d9102543d611b82cea1e7012405150f1846e09c2877c51b027943b61b28363005543ae18d80dc907f22f441f50e9912622d427084ab0b4d42ee01d90baa1cf006406050e580a6147c23a4fe1815200dc0de80b08bfb09f47f0447980aa11e22fcc5fd096617e2834c707085641a23bfc7070efd438e02484a708f143861e382bca1bf1c8437f87890d021d9286ec35f02620eec1bd50db8a2e172286cc0830fd71fac47f87d29113222425750d790de223286ac03b21a702cc868c4e1219f1fa44318892a11702cc3f180850faf23bc3eb490ba116242a866c1c51d9d0f4e1ac83d2a1970e241c2820ca1932434485471d8e0a0f1c38e50c78b0607e40c450c581f20622861d0b9016543063f6886f920221ba85fc189217b40143ef50bb816211ac85cc7e910c621da85bc399041942d643e88ef0fdd42ce45b88ff111542c63808fe090d321a44358908a15f05ec04f50ad82360dba42ac90d10a942ae7a88f49092a3d02854c2870cb9429e1ca8180a14b053c271852ea147084c1b750a18e0a1c72833c70520cd427e29b85f6a13b141c368509b8e0a0f1c8335099885e1a5284bc17b0281227e37e86d91ffa1c4c845889ea0230a841c09011105542560e78e8ea12707346dc484784f642023e7c7cf108d0dbe1ab836ea1231c1c397877aa11f241444b5083a10605c2846c35f076e1bd41bd506b8e1241aa845c90d11e142061d986fd210120c64718830830b047c2cf81851ce5219e43388f591ee23d2844c3f320f5421e7868f1305ae3712842c6f10eb9420e3e688fa86ff0d7c1bf5081854e1c4c83fc83111c623e283ec35f076e0dea83dc3b30dfa0d5c36d82450e260db4109c84311e5083e1078395042541e611590778fc241d64808818a0e71f3c4345071884a114a404c8f71011233e45288e3119d41be38286eb20d60e1c38e506d8e0a1bbc1de871c91cb241440347d18fa223943594805a0b62012835c62b0cb9210e4828842a0d31cdc3bf48498fa221241c0482f91ee20ba464c90d1191419e374871c91c3238c47046c98d920e7a405c161073d1f363e6880aa0cb0d8438387370da10de61af837886fb0d7c1be506382f6028a830c41520bf1c941e8c35907a14176464890d1055416e486889ea0b31cbc3be5057846e0b2282ad0510245414e11a8292a0a321cc3ffc8d90ffd2e662c5819e86ef0d7c1bb4b9795e22e5c1f58b98a09f0ebc1d48b9688ab1c24145862f0cb5114622a838508a14136082819ea097013c05d50498f5e10943bf5047878a0af2822c04b0175410e2248447073d410629b848aa07f0bb402680bc90e323bc43845318e0614c281ec04b03ae02ea81dc04f08ed20d61c0883511ee2132246c45f091940e602780bc906f0b9c05e43018dfe106c3b483011226238c41b42bf850e197a15cc2b9070e0afa81bc28f0c56196a81ac0db01ba028404f815d085a0f147fc503386121a523e5c0b30fc61f2c438846ca0630edc227502f8b5240b63f2902b91b222c2814c23d0da1409e43a8829917a20a2812c58d0da1408e17a9018a0430b94338501f8b2212da800c039200202ce05480b2a03b010414e84972037018404250198156032280bc30701b940561e282b6a02714b435988a1120a239a43cc8ff10f140464868848a01f0abc050500d82d208aa805c06701913fee218872f1ff540263ef900791fe1faa802c8ff1019400e40789010fd940061288fff8fc6209647788249183230c4604ffd89c614b27fdc7070bda1e9c3bf4ff98e120a1c1cf4ff788561cdc1ef4ff589b203827f9c25b04ce00aa7f8c7070d1a3fbe14786609fdb19fc13f82fc9fd70a1c32d4fe98a7e05542b94fe78c4a18ea7f2c0b903c53f8e1d1835704960fcc1b64fe18c4a1942387c6fd0e1d2b2e1d183ad1595) (ReplayFast.packedGroup 6 0x1f7c05b523f80aa48f6323847aa477402405b52398f861f0491bc72f0f0510ae21587370f0548d6916846ca46718ac32d484f8c76231442752318f4a1d72917c51b08f5475626691d4a45b18cc337521380aa191c23d8237242a09d413883b9242548ae28485190da148a62be818ca44f15dc2d3522590ee488e3f480b0a44321e4436521f8076125c13b921d848e11b290dc049094601bc904847708ea028431f8feb0a8e123a90cc2ef2389485e2139178a053065c2c9859520520b3290ac6430ce61bcc23d521382720dea908c0490a3647a2907c6f30eb9483633985c108f547ce8f99204a41713b40875209894601bc04f52078ee217d2902c0f9036a0622901c73907bd48061cf815b82ae056c01551ffa00e031a8fec8130fe2031a8fdc29506a147e63f680c6a3ef0e4c15b51f58dee148a8f9c80d231547c600f809ea3df0b748d0501f89aa407a8f6c51b08e947ae1779018a3d3129c23a51e789ee11ea8f2c2b70139478e037802aa3c314dc244481181f215f4055881105de40643f6880f002a460c118913690230b241658231079a1f24408818ca3bf18cc12851dda38211b28edc49708d5476645585a6a3af0b7481c51d580b6408a8e9c3090d2d474634c85f90c96149424348898aee22228e7c235005547362be818a8a23144436851cb839600dc05b51c980a611ea8e3c01b0591462e27e8470a30715f407c818ca297011c157809ca28700bc05850ff80a6147c23d50f78b06239a863c05b018d42fe268848a903f238440f50bb80b64062852c4d300ea43aa84fc4d300ea0382820c105027940d617a900aa02307e446b8ffd8012031a7f4c2ad05660e7a7dbc4d300ea036a486c05b0fbe401c80c48ff899e23fa482c06f08be43fa481c4d92285240639b917891ff161484f48f7805e4042477c069206923b605490ba91d702b487b47cb80761f2a474c70b1fd1239e01b90be91cb13648c148e38e06429246bc0ad218d17f638085fc91ab133c82046538e02194a328c7010ca111ae22b846a88df115c237447188ae11c2234c45708d111b622b846c87ab0d641ea452b8e0614aa296c7030a59231e3818ffc8e2b1bf438a47118dfa1c42389c6fd0e2514be381852e8ecf1bfc3b347698dfe1da23b2c6ff0ec9121e22c8486830f02b40c3418d815a06320c5c0ad0315120622c8480890b11642424189815a0622065c0ab01950db61ab836c86e30d5c1b840c581560312066c0ab0199031e05580c68907116424140b1815202c205ac0a9016902de05480b690c7218c7db48c389b2452a435c4d72315218e25d88e4820321ac08047f791ee1fda40ac8631029200e43188028fe7218c3f944af920212ba00ac9010029208e4808822914f230c453489b9186226a462c8e3118d220e4718882917b24144734233920a08ca3e3c9050f8d22de4828902910f24144624857920a215a333c90d0ccd20ce486883290c322f443047c991de1f2243ec8ef10f9212e47f884a8f8b23fc3e2488591fe22da359c8ed0d65214647586b2909f23a4359466791aa199a426c8d70ccd12be44384ae90972214257438190a20e0240fc84f07011fde42683808feb212c1c04233903e08ca080c7f702011f1e3fa8100802b1f1c00a47c98f9200523e2c7c50029402e26380ab2015467e0248476a1c7117487150df8836437a854c70921514166383905888f3117423c50498e0e4122827c3b3209d40de3849036857f1c2415f449188be1242244c45f09111dee383877a95970ebc56547838e0e1e0a3bec7070ef913d623084f488eb117423a47818e0e1e02087c365021d0dee1af837a8cbb1c2432e4fef8e123fba330c7090cc1196638486589fc71b947f14feb8e123faa32dc7090cb5197e384865e891f117c247448b88be122a318c4630c6111ce22e847288f7117423d447788ba11da29fc70b0a7d1b3626c919e8d871b0c36650e588ba43928e2c2e320ad40ee22e903a91b313dc2e248bb91b222ea85fc0a9036203e485f80b68587009416181a2a3870b6c82b51c190de1f528dfc2db04e146f626884b6a2cf16248b351bb88be128487250ff808e43fa8dcc62d005546de267909ea36b12cc2e251b388ba144c23d51b185b60c1c82b51af89b246b61888694a1f7136487d51ab8092117428984a708e9032603380ab08b21f543f6887b0106021406380c90906052c20c827b202146a639982cca34f01ac036839ea02343e404183b12021417682e82a0a34b010c05d47dd90c61f728d1c52502c615aa053cf750c123dba052c0a5002e029a8d0c309059109de03090f884df09dc00d826ea33f01cc18e80dca33b0edc1e0813aa33707fc1cf51678b0e1b427dbcfb7098613147e451638386459a429c38110d6214a407c901101d206e8b1881aa2230b848885199838e06b47785075877e112a456d0751159462e2c882052315465e8cb8db3035e37628cbc1ab038a3b5a8cac7d50fc324043f0519384c60ae28c8c461096d463e22e805508ed46362218f789fef0d847fb48b191622364439518b833e007c06d51898e6a1dfa87ec02f21f9461e18b839ea30b01a4022809ca3071dcc18f8696a2ef108c8bb8214a3030f048ae818087bf0d8421483dea2ff0e241084db9838606b40e38db8a2fb0c6c7fa517b8e7a10128bcc36107bd45de1c4844aa2eb)) (q (ReplayFast.packedGroup 6 0x29e0d38f6f0976376c05882df0fc219c444687590b7213847bc84b7014e1a6c26a8f7685cf0b9c06053d1838a4e5c9d253cf88621e0a9ccc61f27314f3639e8670906f013441b53758d4a237c46688a30ca21ac4296535980c215dc9ba482da6b2413231dc2a1105a18ea9e5c06124da00d422b87d510f62234041848309c2059c3058225016223b43f1930b10e21b8c23653c98a9213d29e3c58b0b8920b6443882ca78b1c444338444a787012c0eb80c0a783069c2d452db80624b6a288c5210a214efe0e8904ca77b4eec86793a4a77700bc9dcc1c501614ede9d184e0a40f135490353b5a3fe1f4a9d9c7c90fc54ec601780311b4d4ea60eb81d11ee23b649d493a4a75f47fc44553ad8c2207a426093a709c14eae3f98892a75307a49d3c88b200e431a8fcc0f923f14e9630884e0a7471f7444953a1802a1f1c3fa539f8ee217e29cec4f5269d4e6e030926d805e49b29ccc7590b8521f643e888ea53b0c4426c86cd253a19ba9cbd0cf0161457e8af85aca72b15f4257539380621f5c96d5391a00e20e29c7c4cb03e6032a9c6c01f01454e2e01a84c7092e431c860846ca6e71be49b9538982fa04f243ac46d10ea21dc41487dd04a2002c04253878e9e19c29c2c63327071cf433953818e6645e29bfc1630281409e8138250a6fb0a541a65221a44211b29bdc62b0da14de62c7858d269d4dde03384c7018d44e601a846b2272020a9bac57b0af200d424b84830106052c9ba513989ee44e29bac46b08da120c24284fb0c4a404a88cc58503ae44629b9c26906f14dc63b88690a683146c9a0510fa21e10b48a6536f8bb21494245536d85ea032a477c4a509a601bc24688ef09154dae037845f094a235299ec0432679408e2669022a6d313f492593679162489a9b2c3a90e214d8e29b865b09214d8643988770ffe1f749afd35f02454d6e01f8061092e4d6a9afc00901054d7607c931686a310cc1a8535ba5b6470492553598852068a925c03f24952ade44285d8956b2aac55a847f156d4d5e1ee873a9037206c115535583e6181c97d53538b2a164c9a753518c6609529a7c63f0c861b429a6d22726974bbc3f988b4a693016c25653478062016c96d87d50fa6203c80384aca68b07a486353438a264d062508474a67f0b74060533d81d24cee16e80bca3f302b422c806703d200548fc53398c32170a99bc295049905e60ff82031fd20e7c0bc9184a02f01a480b531f809211748cf84750c7e4c7c915533582fe05dc1cf53338fc23f82998c5850c3217142e385150a0e44ce3a99132a3b315f498b8607200a4762997c4c910954cb61dd837aa6574ae405b5329900622d2993c46713e94c9618e831f073d4a3e11b928ea29705ec03480e722954c8e2c286190b89461e1899186a6430824105839ea01f011c03480e7201d489e3039226a63f165425b501781ce405a98ec1d3020a068a98dc7d50fc2450a98cc25f00554c5e0f5858303114c5630f85c2a4db06f493692daa18b05f4862531380e201cc1cf519b8406466a988c4d308be12da987c501261b226c428489989c61894280863b118a2262985c4e30a5a140484788a0a3db014c8f6530990a622a429688c70af2169a8a7d14f04554c1e2be81e923fa0622982c849260720ac153530182fa05d41cf51bd88be46f297fc1e5018d4bf60f9822aa5f74bbc11592f9a23a1fc2820c17b2081418e0229062a5ef074c82052f5808e027c05182af01e14bce03c839ea5df132c97744ad83d212b406352f181f2048a977c1f3018d4bae08280450a2e4baa976c04525d705ec09e52e98a6613d2973c067098e07a40d592e5818e402405851bf846e46fa971c64724d54b8632390fea5bf016c04152dda57202c296dc16901054b6616482cd0506109c19052d7809e4b5617280c0a5a742e48c552d18ffe1f92967c2d501654b3611e8630a59707e447352c9a56e402a963c3bf056d4b1618182c8a587132c0fc80caa583041409d825900554afe39983dea1d7136487552bd8a2e04fa95dc3b906f14ae685c846ca56f1fb43f080b2a56b04ec09e92b38df60de2958c73d0aea16aa957c6f906fd4ab616f91a0a55703e40d888d6a5534684953c23d0c914a9613682710c8a0dea951c7590ce14a8624282ef0c961a5294fc45d096d4a768358694a53716541ee81a2a1df014c877529985be19ba94bd1d50fd60202930c4cb24c14a5690c9018a31f191c8c7526785aa0a749338276a527401c948d2192015051624290b5201504fe0a28019027d4a3e1718270a51b16242c59178a5170b5414e9289a20a465487c528785de4a1616f82c8a507002c800526f8c8a190493752818ea61b4293fc63f0c8649f68b384b6a4f70b5488252798b261b4293bc31b238949d6312827d0ca21b8c939c8cb110e18ea938c66b23231d6c3a9916723221b42937d1670b8e17143a9909ca4db4654058526b85d219ba934c2d5203a499e8ca9104a4cb072c27e88eca4c721bc3eb921fa43e4412930c1f9018d497e171866ea4bb015432391b2a4b70b9405e525989b2443a924c47708ea492425b52578b1e1b4292ac4fd0245484e1719212a4a74024805520980924822928c7550da1493e3ac866aa49b128c323919ea49713f423552498b1e18fc915524784e209d490a83b906f549161dc86fb06f5490e39e866aa483) (q (ReplayFast.packedGroup 6 0xdb636d836caa5b1bd41bc552b82620762a94c2af04e1549e3908766aa4b1304a19d433228503160d780c49fff3ffc12a55238ea65322a90c7290ecd4c6e017805b26360212a8fc3b90df209941be551d8c664b72a8dc7290ba61d9aa8cc06300ca1fdaa8bc423089d54561de837aaa270ef43778378a543131c950551190be1f92a87c6fb027241f2a86c7d70101542e49b802aaa130f0c3d69070a81710b4a0550af808a42baa83c6eb0e39535ea6b85d8aa0b1fcc45f5503878a0e7aa80c1c5016953fe0f481ab01961fb43f0880f016200140c354fd83aa0302a7dc2d7039e02d2967c039259d53e67f5848ca9ef23cc38954f580ea00aaa79c53b0cae0e7aa78c1d1208953be177912ca8c7132ca3154ed8da2118c9c954eb8c2a2cea806c1c12019535621f94d4a9d30eec1bb51e1899e4782a4bc537292d539e1eb82c6a9cb149424854e382c608ba8c2c17b2309471e16e91c6a863117ca1854e180c607b406353b5a76a020a8b4c01722d1537e01084550919537626294b2a37f011c8df54db80de1232a6cc62b0cb1535e45f87f3018d53563a08404a9a707548d240c583d208b440c8817101e401c06580c5095653460048188a99f0ee41bb54cd838e4512a65c591222b135488a4235855608d413654c98c8a190436854c789ae036a9e5c4bb279553161d48370a98707cc5d854c183e2431aa5fc4d900ea195424645f7898e17da8d1c7e30fae1f7c43c8061098a020c8d18482a2e30b8c8b8484f8cca213a950c067200e21e49509018a38f039418391c7017952f62be81af031152ee02191e8a973070c05b54b7806a126c23554b580d2038c8a6d14d221e502aa03c03b08d54dbe2bb8885200e181c97781f300b24dba2fbc879200e019ca0380c70a4a17daa59c061090952c631f864322ce170a46cc1a711b152be23588b10b4952b681b8472a9570714911c5a9244622d2a54c10d09e9529e22f84a111a9529685e80b08bcf3edc2f38aaaa94750a405a54a18b0a4e62a4fc14f118d14162ce86df0a094bce03b92f2a93b07549e3549b812a0f140c05499a0221f7aa4bc585099e17d2891c347224552560db9010a927013c23d549180b613049dbd3b70105523e0308497010552362628482a917009400d8140a913124c96e548789c61402a42d11d11221382a41c42304220e2422750d1a1a202c2a40c05b0982431c3f5945aa8ff06ac9f8547d80ea134c245547b8782113aa3cc24704921022a3bc4a108e551d624d84e0a8e70dac52950a78782429c227547184260dc2a37c34508a151b60f48186a8d701440a0802504e551a61f18a96a8cf131ca03546589821382a31c1f9218d2f3617080bc94c30b6405b4a5994b2296c2338a6087f31b6438843ef87f20ff41f78bcc96032c04a308aff07c22c0aa30cb0107ca0fac5d5544b85d219c25d8c05b276a02125d4c0f9006e512c0c64b0196022ea41fa8bb0a8bf330c24a8caea8bb14fc2548568a3bb00d48ee945b893600d40415459807602caa2bc4c120314366260805b21b2406218cc31506320e7aa2ac2e30c914046802900709964042a29c70b0e0a15b296ec03b25b951460ac802aa89f0d8c11e9166a89b1954248544b90261f9405b46998e121c1c34c54499d5e125475254478a2a459aa22c4c10195510e01f846aa6cb1b6c9b254418076430c235543f8e121c1c348543d806650ee02d8084a87301dc24647cb88ae1f2a860d0c1201550de803900aa5874b0c46bd00311ad50d68d380a2a867016c8ffd1ff0fbd17de0f285f6a86301d446a542f9ffa0622a16c1b90afa0622a15c1cb27f250a681685a6a84f500424a9425911a21bc92554238936351a55bc60b0b0607ac55b87dea8430b341648427062a0e7aa0dc49b092a506aa0fc577097a12baa0ec1c71e25506e7919419a6d6351aa0bc545091550563f187e110e2223423584e109ee18042e5541380ce12129a3c1a9268d4fee3f0900727f602c2a08c7332761503e01d93b8a81b027c05082832029502e04f80a105064cd2a04d02b0b59501e0338482a40b15f4902540585ca0b32a01c8b10b5523de23588b10b4d0c96017805b2176031c87c808308320524192827b11ed500624a93a4a7ff222c27053fd83863c4a9fdc001018d4fe601b81cb01614fde34f8f0ca7eb018424153f383724fc601d80b0a69305a40d480f902461fe4803900526914fbe04f80a102a23fa29f6c4d922994fae36b870ea7d30a3c32d50498e5e17962f29048a7cf0a0c15b4289805643b4144839ea7cb1cc425b534180a64d029f1c0d104294f8620d8764a7bf125427053dd8db61c4a9edc41f22f14f6603a84d301b94f5e3908764a7ab1b7c1d683f721594f4e37a873322f20e1421391c506f14f2636c879127894ec60c883dea7531cbc3bf51258aee44929c9c585247b135425b40a7814e357a890d1670ea6170a6dfc0010161029e7b68f371ede12a424980a71b7e124c02782dd018240e4072806109763dc471f93a52752223c9c98e8e9b7f0b7481c80e5009e03040d381d503ae38fc76c93471d1d029e25480a7005a00bc01993b11b7e146c91e40a789263dbc05384bb1bb64ef47b840a7895211742498f6f014e144c22e8c7f18f60b7c9e9866f0ce23ddc321927f0c7e1d4c8d084b30da200949e49120a7a71a6c33887591ef1) (ReplayFast.packedGroup 6 0x1d424850b9816e42e423555cb8afa15dc69a480da496203490255c9897e12f47e955c78d363f5aae2c4951f5d570e79784fd1cfd55deabb924aab8317b42f8856cab7f01c41048539020605d40b055bd8e121242addc1c5244d56e626293f4ab6f135c1889134ab6b4104aa855b3897a56c62c1884aab5f15f42bb8ef2ab5b160c0f5818aab570c1c16555a98b5216b4255846709c1569e1b283610345569625f8ebc98e718cc3354015ab4a31e400a82d1007631caad2cc6705be0052ad1c1e50ebe1772ad0c4f72945544605b9511080549e62ca9278802b005401d8c6718f20b5c639c0b30fce21846395217859a485c164559f84ea4f4c33954c38926235200ad4c30029567629a86d0ab370074014826cab33135c0705595820a0692ac8c6f906f1560e35b86c50c9154d61db9516aa430d341a794c5877e0aeaa61c307059208f48d88465297319bc32486f10ce15186821834aa89b0b348b892a6a553550c95454138de21922a00d55b1115435e2368c25a1ae55b200ac0151849409e0209026a3f3131c8fc53c9875e4f22256c1a909594c1e0d79306a3e700fc8f952c180a24b029f1c3332a694f7626594c287df0fbca305363897650028eec49b23b94b2e2c192ca975306c45d451d9835e47629a4c4cf26c54ba601f959084270ea410952658f2e54ca8c5c02f2971460e0189348a2ab10b49f1513988ae4992080c35d020108ce1ad82328f8f0d743e3510b807e462a880c42328f508d60238234a17b131ca094ce1882e5482654c6db2989312e268944c98870ea49ee4c3f8b1a4ba261cc1b5230530b626b910086ab013c23a41878dea437200acc39002a061c6218ce106aa319c34f8cbc86ab0b7c61691c52a860bbc6708355099a00ec22b959d187d30e661c801486ab0b7c1aa4c43989632a45f3c58b23790d5600a8187007630e461682af008e115c1aa91c5046e550c177827119c2133461f805917ce310c6255041a1ae11b2621c905046e011c820810507164a925f3d171046e0d546218be707ba5324230810d005530fe055835d06b61f243f79018985b316c63c922d185930e663c81870076115c055835d06b6019c26387c50f924ecc3ef87ef034e0724059900b018e30e416c82ef03ca442c8e28c3ea083011c482823722e2043413883dd299130b601d82d9185a02ca64ec1d325d5061e1ae8359035607a49f890bd030d31d6267845f225d005600a8ccc986310841904c2d8fce20a4aca4bf18aee1762344c6890bb9005600a915518712fb634085dc802b32f45f6801519c2133401d80af0156030c1ad8357185a05eca0781c50c2230c43f387e50fc2327483188292056223497a829509c232a462d936b04a6335c233922697db115c0558bf100b62fb2639c2d72b05311616891a0802b32f461680ab1862005246ac45f11a930c622b805917d930b6260803b08ae02ac1ae835b00ce12543e293b310da222c235859f09c1005665e84c1002a32a4a07845f09a223543ef936f19ad2fb60e293b2802b56645f681cf0372072c0d384930076115c055835d06b630c4622940709ee167ca32888d002a019c616959b18a301148204c4581560d741ad886d0f8a019c2528c72986356640e78c7497db06e40e581a7092600ec22b80ab06ba0d6cace87c50fbe1f4c436888b0166501c236859f28ca30c46228bed020a44e40428051048e3142acec05b17e156662498457015656649d993f100b61f845f6888d2a995666acc8c9d8926503c3f0888d2a9a129464e4c2d894a30b2acdc4a51885566622b80ab00ce4ece1ae835b00764ecc9f85099a1321a42a94c0472a513fae3158feaab2f1294831515580760d741ab93f909fa4552969c03b25a64fe2acac35b06ae00e412a5155839645543f148d9a80e23649f8559388ae23b2ac8c35d06ae13f4093558f8c22169aac6c04f0181562e0b48120ab13074c88555878946467aac1c35906ae070cac155858b124d3aac1c43d0805516e030945aa84b50949d2558189761264a59557f8b0a4ce29b4c1c126d155f67f480a4aaf7181cabcc577285555de85c91caaaeb133c25b5573a32a021aab8c12b005555be2d884b6aadb12f430184e0aaa312f4aa8556b80b64bbaab4c5770b51559e25b913188c244c2ab2d3c303ae012c082858b22d604f42e486f507760b841bc472789c61c9c987535d83524d72ab1d3830b514d7e1768672a1d312ac27048038c22126c01a84fd02d2070487487dd10064d7aab0c1d10ff54bc60d492f0a9df53bc805555f80160942aaec075294d4df6177937ca3d713048f5555b88b215dc261884aaab318cc239522f80a648baaabc4cb26dd555602484a308e94e9e26093a72749554e4368877200e1f7480c832b0109480e0cd9202a04f409c23655518c161382aa7c04f0a2611d2a6bc1f30996181c2bb94d6aa9b13049d251eba3d60b22997c577265d552e03480e721f54bee0f992fa86db133c26a865884270db41099364aa9304140ce51cf88be01e48e75547839607246ae55458d1e12daaa1c309238555063928748a32f1b7439287469b7336e48cb553f8ba2527a09bc6fb026e4cb2a9ec27f0cfe42c2a9dc6d72a730ecc38843f9876a0fe2a9bc3b30e29546e20b951aa0bf215482f553587561b6c3d093c4aa671b5438855318dc20dbaa97c8690e8d)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3ef87e3105240143fe935d1dea080c0ff8fe9014a058c094812108ce5bee0088254adf306f4b7bc1c51d551b2635e86c8ab2f162c0ec450f8a1e041c09e54e780de565a283c50709e952f618294e69ffb07a47fe94bcadeb08c43e256f398f24a6431992dd2de306f40e18e8eaddf06f497556ed8c6619b273bc1c31ced5bae25d93de85130a24146839ea4c712eca3a84bb007602a4446888b111e1f8443787d7243e498c236846b2c7e1b8c27c884eadd30c0c99a56e780de1294051871d0ae55b968d49216adc71a1c809857b10955b86374875cadb30b7c3384c7998f200ecb6c55d38076073cae991258e824492b6fc4bb2b0258a433b963eadbb185486a56db83d6387ab6cc0b30fc621c4b6756d7897e3992b6ac03b01661f8c438846d0fc222343ef8879200e510463e946498f331e40e192eaada71d042d656d189964ed2b67c46d2d9b18cc94c52ebaa3a4a6263cc2d1007631e471f8f6f2d6a3dc497581a703a602c476c87df25ce40447b68c751ee94bae9758ed903565b2691692dcad7f3ddc34d8f78a5d75ad49758f70a6374dac7e34c7dad625afa63cc03b1ede357c71f8c7918fa1304b6492dd01624c6c3f0824706495b2e9c195a8ad93130401d96a328ea086e10d822527695b1e3a786d0ad8b1804270537da8764df485d56c385de0a541a54b9b97461e545cd56c183e64ddab1cc64b2c715afe85e946726ee402c13f90b1119e54fab5ec4250d2d5aee611900b189d59961b29664a30b039c8c256b989ae081406d56b79e4a44e473e56b5aa9a5ace867940ead63402c33f90bcad5f1cf420456ad82964c2ab2dc35f2cb559c6b388086ad571874903568581661f8444687df200e1304b4290c7043e5192b54c52529195a9e183909ead4b0f0c22756a389822234445888f0fc2401c3eb9143218e085c96f56a18b2218748db55e5a4ea5792655ccbf092a32aab4fc87927e95a761b08363059d5a6e6ca84971f795a66265884aa59b195496656978042006c04f532d8df24cb2b4ac06f091d46fe15791bead272fd45f9839ead2307247b85095a12a3ad2b47c1c31edd5a367bc81c91d7d4ed602d93b4ad171c1c34956899abe073c6c343258faa1fb4192568785b60b32b42d105232a4b7ab41c4951e455a0638287070f8153ce26887c30f7e1c6c3b992f3091653cc246567fa4f2069246cc7e110de23628adc45f237a1a5c9c9858922b559f60be851d0ae5427628a909ca6ff59840f5937eacf700ec2e185c709ee069c85c56799a5213f46c45677ab9a3292b3ac1b1016155ce14e9573259d55a63039568ace7074c3fd5671852a0d9c137566f81ea4292b16c1032c5909de24b82768227044c041566d9d5e3f1cb35d0f71de9431602890c4acd34e6c6bf5667a336427aa52c1ab294a5982b32c35f02814e7e30e939e8b0319942c0884aacc7162c0d2566183564c5ab2fc6790bad59764858764a4eb125424d8d74a4c72234447926324e9596e1db839ea72f4e5caa856598c1643528f9c57d23e5595e26495b0acab14741ba8140aca714940f28bf0aca315f427e81b50b4d593e25f8d8eac9b1c2c38385f8ac9701d446a8e00ac930c6c84f562980c258a2b23c7d7203958a601a96290109585ea4396170bf958a69fa848528b6052cb14484f8cc6213ab22c7a920b1590e09b837b0dea172a89ec1ad02d20dac89e5641820600aa987c1eb2c810f3e0d693172b5a0f3c07f930ea2a307ac8a8935cac8306b4114563f88ae21e49ac884aa02713ec27c9012a6c300d40b4924b09fa07049b05051a496414492a483da23a20f2b1ec4250f0158ae285962aac7712fc7af505d8bfa09f40b7905cac730bbc34954ed8ea21d5ca76563782d24772b1ad24b09fa0704a04d40910e558ce0f585830bb958c62e1962f8a8a1ee293ac061097600d4446888b111e21bc43c87d7296e11b4a599275010958b60828210ac57041c61f5629918e233c2fe56278dfe1c0c2ef55a389b20c6c46195a301c108e611c8630ac4b07d42ee56238eae170ab10c29924e5587603a961ca61b138c9869486ac3f1a7c6c9561d8a6e1242878c04d05c243c299cc5850e7a4ce2089c1130f8949ce31292730ca1586e34f8e04ac3302b4ad95617913623429bfc22b01ee4dfab0ac7d111e10426084802aac2741fc3885611a0fe0a92b07c6111ea92f3602180e317995836034917ca30f0ac4155839e82e700ac081918682c305cc08181608333037425884d700560b3c06c81570331582e0f59606abe3011c15895f0ac1300941365607835a4512ae6c4d32b9958163b888c2a4ab06bc01a816901f24952afdc57d2bf5580e24a8deaac03075c88f55ff8022049aafec1d5223d57ee0d785a6aacb145cab255f982a204245cc55f7a00a4d72afac4430c1a08b2af9c1d50b161722af8c37304d957be0f585830bb157ae0e095eaabdb04140e8813cabd713f491355e98c3e511aad8c0ad2b6156562c89594abcf108c22541998852066410855e59f4e125c6bf514d80d2038c021914ca88f171ca2385caabc7070c116531d8b164c72af0c6132bbf110411655dd80d2011c87655db896617242aa85c6abb33bc49ae8eaa9ce706ac0e28e72a63309ac98c55d783c656540ef55d5807606e4ae895d3a05a02daae8c57d037216a2ae7c45f095224c2ae6c7090e16) (q (ReplayFast.packedGroup 6 0x1f1e0a6930a8d0b1a1479480931a8e371424c939b1cfd1a163e395b30d0a12640198061098a5acc16896fd1b5a4b6c3eb888f274a1a6c6fd92a31c0d5bf624c82d927363a3ab59c49900c21314b598c1d1b5a306496d87d7111e4e9434d8dfb1c0e5be62898759273219acac2c5872b095ace24c84c508b202a49de80b327361f7c34d88792b0219dc42585751d6a3afc2899398acf71d6433646858d0a37d29a8c8f527d50ab60f5935d0b060ab2342ceaf0f8e56ccb3d81692df200cc0308f6f05b20dac8c586850fce1f8c24988290ffa4404094801109ee4d42b3dcf6f0a26018475782d923161f8c3fe87e7105200cc0b4836b0d0a4404249801126a34d4423955b3812633f401c80931a4e56cc6af565986d62c8ab1fc3cd21ed589626b912eac07182c0ff5597a732565c2e55487812633f23fac3cd03491f1e04987c71a7e3c5c73c87631b811f1e3e383cf1bc612649cd8e988f8f024c6b4476389324e6a359c49727351a168c5919525b50f3e8e381019f16580c1e795db020237d2273c4e70f8e22843fa852d0ec6181c2bb9624820300540548061092e044402084c508b23f0c9dd81c50fbe1f8c96e88ed10f222143eb88710c6e18d427c94b32b72020c04287012c7e4d6434281670482199480987c50d66181c080889d83d617721e7d6031f16576c7b78599022237d403084970082131422c80a9002a070c47693f125ba1f7c3f186370c6a401443c87d7296656e404180850e02138ca4381670482227498587c5079e0402b01cf8b2bb637d424b939b1d5d576e0498d7eab670b643169299046218cc73a55ab840a5652aa5c19103bd52e656094e915fd21ae0f1886a955b0ecc15040e78dea0dfa049d1b1238e024c60e80e701262ab466d40e7812631842e680e700d2024c1cb839d060e0364108806901ce0c1c06c809321ee0b7c0c88c7f03860b6452753ef83a2412a40ac81526b94da624990ae81274da4049539788ba0124876536986c243da049d1c7012543de16f95aa83ff160c0f581ab01521324a5280b100261f7c44295b30cf21772049c1ff00d2039c0499017894e42ba0bcc03914c1024e0498de303fe01a4073830701b201140cc823b02f2405c26b8093215e124c9f78f971e363b8c01c81ab272d05e6073817883ff471c0ff809321ee378a40ad5ef102a22fa0ffc1ff012601a40739369060e037426b8e7f1e363cc402484a72356182c23a8f2f09ee55e29b4cf2903ff07fc16c82d1012601a4073830701b24da47b351858d363e7a0ffc1ff21ef0c1c25396fc86a30124253918483ff024c6f193ef060e01a407380d903ca037426b80931d323e5c0de8fe10c1643dc3f28ee3223a080c0ff822d1fd20d429f7c0931f154da6253804927de10a41655185a66a027a8a5c9ab049226da880c03d037e0dac0904fff86d6095273ac1c906d63ffc05b4c01ad063ca2557c4951f752ab626b90168d7f30045ff839e8c5b0c1c942430d88c652e2156c80f11721772049c2ad055e024c16884650cde19c437886490c5a2ab2156c30701ce2abc049d017012611940349185055a39d418686be9ceb119404980e7230a0acc0bd914b008a01a406c82df250a56ac012823d178210a473a46bf808a12c487682af05660cdc35f40938126405a1a4c87108e1024e1a4933d0126409e2698ba7ac0637d21a4d01706924cf404984d71c0236b49b48dfa869346c499e80931b8a0c1caa5928508aa2e9c03480e701b20b7cad58429003608c480b84d7267a024c813819103fe576cb2c87590692440404e5027885208440a8809d052a409c31986730ea645e2b35c69b1c0d596660c8c1d1fd15906a7480a4aafb06b46ed55679b4606fc6d94ed783623b5a95ac7530eb6559a35fc4b10cde19c437886490d7e18b4b20839ea3375644a96866ca01f161430d967a95270574248437dad664d8a04dc5172731024e1be846500d2039c18380d92386024c1688aad0596009400d823d08522abc159809b15262f0473ace750596064495a4e75a70219ca549c0e700d255f4183901701b2024c1688aad04762abc15982cb079a5a748e1900f09ae2a4c61d8eb92336554473a888d0356203cad6500f9e522efe16c8f6e955f0b441a64093a02e0c1c8e1806901ce03641be957d08ca2abc15982ad0126026c0cc823d177e4a645e0c6490df21bdca454bbf860e5a7416f84d709722efc54996591d712efe0f28cc31f8e3abc8cd966a955f4614183969d00d2039c06c957d05be56ac9428429003608ec04e933505be2a4c61d4aad860e0b221bec30701ce01a49ec957d08ca552c857970105660afc1be8bbe952706f4b64437d85a2039c03480dd09ae403caa595ab2d3a5bf421586b50d7e1c141be864915262abc5598ab115322ab413f868b0dae092c9394bbf81ce4f64aa59701057e55f45d3c0e700d2037426b954b05be56acb4e96fd174e2efc2158bc10d163392b80c06901ce0284b7fc01b250959ee3ac967aadfb01a407380d905be56ac16484292dfd55f6183849300d2039c85780dd27b2036426b8cab28be0794b7e84951d4a3ed40de8fe10c161f7c3f29005223a4d741158eeb02c6080c0ff957cadfb039c0348493215e3abcb7e8f6eadff006c9f756fd837a039c03480dd09ae3f1c249900f1e524f64a2f8cab01b200ec16c836b016e) (ReplayFast.packedGroup 6 0xd7c3238272954f180cabc4a978c2215f4ad046bf89b23fd488980de872300ec96e80b3034e5052048cc7b280a0e3c1c6838307220d8404881c3037e06b40e38bfb0d7e4c746094091967a5c6421e836306c20b3c191838d0706112ca0280912e4203d407880cf06364e5c553972f2e3202d43f0888d0d421a7c6748c9506fa125466a9551201e3372048cb3d01225c6421e836306c20b3c177972522e20c8c1c6838308965cbc39e8669152e0c6c34f8ce2954f1a7c60f4a97a80a5c64191835f01e22a5c5538b97016a300c5fc824920164e4419a4b978fce1f7c41f8861200e0cd4a3c96ba967b0244b8c843d06c60d8416782ef2e4a45c4191838d0706112cb97940506be302c62781c3016a1f9c41f83350d3e0a54658831b01e25c84b8f8669154d0246b8c843d06c60d841678323071a0e0c22594051846316407a80d12e12024459e8b9703b25c6c0f14b9786c20d7c5a08b1c967b0d841b281a7038606b40ce8bfe81235014b8c8323071a0e0c2259725087a308c62c80f52e120d8c1b082cf01a2117c03a90ed0122134c18d917106ca19a425b8b97033a2cf40e181ad2acd2e5e2dc81e2967b0d841af8b1d172e2cf434f824918c53166269845f06c20d7cb908a97153a3edc1f584b72bb616e40c981de9847117cb92836306c20b3c8b8838d0706112c1c7835f01e20c84b908a97153a134433483eb096e2a9caed85b903c6077cb84901f03260ad4536971f184607cc62c572f85a25c92b96c611007e509427e84ab11ed5cae0339486ae5312eca135727887a26ba534cad3017229a2b92c36306c20b32b91c49925b55c861b0835f15532a5c54e83ed155150161b1836128095c7e53b8249152d5c7628d8354ad4740249f853fb911a4fec445537d892a5bca10dc0af098201f4017849901da5a8c9be84e10436450ab8dc36106ca598a7ffc03d1ffd478e02191e2ae335c446345717809211d2b8ac79d04595c4e1b1835f0c8e09d2b88c36306c25c3e16f82cca6fb00bc26087df0fc6401c3eb937cae1b126cb7955b1834a06742c581e2a19f1f8443787dd243d03fe867947481fb160c0f5860b097a00bc0ff94a50356004c07f80fd22861f7c3f287e1200a2214ad8911d111a56b4af785dd0e5608b4aa8840d0f2a1d9424c8911114614bab49c38f071a0e0c1c89692a1a300dc86851e386c60d9422f91e2ae13117c1b18365008a478ab82c069272d2d065a083ed16555c0e022817b2cc955063709540abb70d841af8a5514a60f8452b548781f24c1aa27c58b2b4d206e40d8086a5d71f4444a8502a4731be4368522184562fc4845c885102d410e29a85068d0b410c91c42bfa4424fd2080d1c70d0a0afc080851f892647b2080c2bf02021a1426280930a3e521c8458d87038a4e94446922f0fc2191c05880391a8d45ee16c8d5ea11743fc5fa8bf30c7e190c8b3809b1a7f1a6c6ca451f8202576a15fc51f0202024c15f94871ad20df46c3451f8202024c15f91b12e1233f469f851f1abd34fe2628d6921aa18543058d95201e363228fc1c305b24bac69f42bf820246c4b81414d857e536422a82708203471c34284c5029a1264080944f277a48bc323851f1e5e3dc424c802f00c2070c16c914321161f9c18390f705be0a54430834b079a19c4219917a8a3f024c029847d0646439428f97050386029ab82c02f0152126403084c508b2450c34d87df0fc61f8443c87d7111a560404195510cee058c42596650aea468c04d8fdaa89f04040a6849900c21a14262922f0c8e513c6e28033183230746fd93a51116223c43c87d72b72020c29281630a3643dc31682df004a43bc0ef939d8c8640a41ee939ca89f48bc321863f183230748b3809b2cd5468e26b970c89cf446c73b4101829a12640808685098a11f404984a91bc64ef47c8851709ce193e0e18f6689cf00bc24c91430d36468c30f8f9e829b040403086850222131422c970500a637d4054802f21ee18b41e680250462513c65e8cc11f864eec3ef87e310f222143e287d723da146c24995b9090a020c0a6864f02c605bc273813d0306077aa27d22f1986190c029845d21ca147c249944f096e135c7b7802f00c2070c8a187df0fc640143eb80831f8e058cad692f71de95c168d89704ad9f12cc2e448ed8c8e48ba080d1c70d0a04048d8846511da21dc3ee945b02c64a643168bc1847a2f02476c497079f00d4b674101806a125c2328061098a11641918f6f236204040e188ed27e24b743ef87e30dc621e43eb94b321f2020c327864d02de0f3c31d41018202370ab86c5850c32440c899c5850a2e58acabf875b22655c2e01a849701661f849e543cf88ca0f3ab84c4951ad15c1e27b8354ae0b0f3c78b570381260f3c6a14685a38e1a12283c10d0a0d5c0639e87b8ac870eecb2156fd840a03821a4c3490fc55bbe319869b249e381ab59c10d187d4e6e17486470cd939de39e85ac8d0b46c40498685273639dc73e8d430d66370a73bcdc50126351c1be84950d664f2c3f08e7722854e6e3428465079e1a149cd8093092a131467e8dad00c2509496d8dfb0faa1f5c437888f296e1a6caa884f71c0e5284700539b8d0a4e6c0498d27092a5bbaad9c2df15fd4e6e1be80a9092a010422c806127364f2c3f0886f0166487ca5b846d0fa61f5c31b824310f2223c3e295b92aa2))) (q (ReplayFast.packedGroup 6 0x481c79785851e52086c78d941b27de3354ae784b680af481c7978f2904363c6ca0d937b1b8a015c3e88f332ce65bcc9fb52079e52086c78d941b26f6371401d90a527a1454e0db8f12a10f00ec22b80a90afa454a10dc05704364c7228fc7ed10f65ac210dc51f26f63714017920709ae133c9f78f291e4602cc1688e2d1b8a086c843520780ae014c22e851b08f612dc6308c5d26f1454e42587df18c5147e28f8057a6f637143e88f3318c2317473f805722a63cbc9fc87df200e3ca49038f1b2416124ca118d471206467c71682df26f24a7c78684cf206a3c8a905ce7f22a63cbc79492071e364dec6e293f90fa2482c7995423892612647919417a94e478400b8079246611da903d37b1b8a44e466a9422a2a74dec6e28e7f1e52481c8a98f1b19aa351c24d93ef2b9e44ba66ad37b1b8a1f44799956716564fda02bce7f00ae3cbc66a9153a8f2454c794937b1b8a1f44799920724174fbcabc5207806e02c40e48f12a2a73ca424c92a91e45335678d8cd51a8e481c78d8cd50b0a4dec6e287d11e663ca4ae793f72de6135c25b4cd5a6f637143e88f3319aa124c59593f71e5133569bd8dc52ace2cac8438a8a80af39fc9bd8dc50fa216649fc87e310e2015c9058f1b2272570c24994c718023354a0b8d470aea01bc8a994f90141482e73f937b1b8a4fe43e88f3324164fbc794957998c2317434f8f0d253e4de494c53ef8fbe21e480387d11e66135c2678e2d2d623c8a905c45d00ae39fc9bd8dc527f21f7c80387d11e66318462e849308ea11dc9bc863f096e135c2678e2d1e523c8c81a900b1e1a0bbc90582cb24560f7476340579cfe4dec6e293f90fbe401c852801700364fbc71680571e3601246a390bb05de0b2202bce7f26f63714232913900ae559e9b58c00a98f133c6005417a5a618cc9fc87e52056072c9c185aaa7df4dec6e293f90fbe4014b5c94c71d8e079407c942ca6f74dec025925aa6f739fc9bd8f2f282e38b492d8017009e010c9f796b91e36351c4398ec70ffe4952a7ac2c101bd505ea0b886f27de496aa76c4f72b8652ec78d54178fda4294a0b901900b6351c021925aa82f1f447998f2f1cfe0bd478682dd267a40e46a38f1b10063ca29f7c04f00863c6c6a395c319a94dee9bd81d505ca02fa9bdce7f1d8e4fbc71682e5017a005c02780431e36351c9bd9346a7df135c17280bd003a44ba9bdc49311aa3002903c49b1e5114ce30d8585240e1dc429994ed2c614aa6a5380172685482e24c8d47012648447168e7f006e4b9a3e8c7d11e1a5b643e88f0d05be482c26a8c6118ba19bc49286f1096e4e4c9f289310eb9482e3e88f0d18c23174168866f0ce21bc426a9113255144ce92185aa99ab52dc7944c5f85ca316e05e801b242d24c62c6858f09aa1dc4338866f0d221d549bd47d19e52317c7168c5b1e5e16143e88f1b1262124c26a8c6118ba44bc22f8f232266186473f89370bee00fc30a886d08d63cd427b94a098bf316c79787d11262124c26a8c6118ba1b349c98023003a573c06d8cb1266a18649908919013a24dc1df82271259316e3e88f1b1262124c8528f29274a22343f0940f241637123e8ccd51e5e24c433a85cd1e52124c85293a5111e1f5c44687e118b6317c25084a71e46351c9dd806125b61f446e28e7f27de3b1a498d4171e5e24c466a8f1a926316149c991bd180224c2a3cd1ab1a8d505e9058dc5038a3ca4308832309aa42947899087087a54043f387e50fc220fc88e888d045e4e940b186a11e6a1dc434b82ef066a0a5403f80a51a8d482e2cc82e5017e02f400e804b203e0772852d0a51c5a130479450a5a14a482c79150a5a14a3cc425e8f28a82b449478950a59e5212e425f8f33237a4294b2480d1272317bc34b53319e3639fc98ed2111a8d482e25d8f28a2c315f4437911b00ea50c4a5384931e363ca401a846d0c6618440d79135a48616a244ac5cd1e52316c62f8f23093212ec89a93a50fa302b425d857d08b212bc44588792b0218a424c93f5111e1f5c030886f2236184496d81af0b52169c39184e30dbe1f4444a8503006a58a423651359e521f848078dc5238e4fda889d379253d403e0dc91429207024c9fb418d837215f4ae888ab116a40143f48c63016a0004002802f031a50b46a383cd03ca3ca48078e2d01263c3448190ed8d3e3cca807c3cd05a2401c260901905de0b2a6ecd1ed1e3536ce99891a303b1369e01780b699d301a4acc462f851618bc32e4cdd83d24dda0b9c23702e52cae04996f29603078c0ef819502810fbe58083ef16562c6c1f18b1c96570fcc1f48b2a97bf33745ef8bd90f2a2f8a5efc7930f462f7a66ec7a10f3e1e345ee415382a2054c06d418f9bb2369c0da8db282af156ca0b412f82ae063c097920a99ab11749c94cb181ba10b406d45e98bd237ec64ac1bd1d6917a60e081c51b590f4639483d08bc717a42f184b69907191c02a827098f7011c13883b9230e469c0844c63837202c262cc1b705ae02da627c02f0932086c16896849847126425d93bc82b313c40ac810e85cf01341734a7394ee0cb45394c1f8122320a609c425083e1cea605c07509a61232601c4d922c23fd25ffc4c121752fee3d0821297f3135489a436386c60d7c0288272972f0d8c1b2845f29e92cf62338126871f0e3c1c19713167a0ba415e4b3d86c6) (q (ReplayFast.packedGroup 6 0x117ca73806f0b4e16a401584f70e7a522c1dc95910cd5318610d8d4716020634763810502f6011479780571e6242940e891a5027a03a407184f71e1a38b4a0e8c5d83e6180c2bb85a7115622d4803881d01960cb41164b0180ae3cc479786030aee086c6a390a518c2317473f8b011b8a010ca7681c10b4e22ac815889124163cccab68493256a3c6cb4184d1296a4dbc71652b58436351ca5d8c610a1231748cf933d269e3c3435090ed1e69482e34f933d1e192c0673f80571e623cbc30190a5154e072c86884f72b86124cb8b8f1a831b086c6a380571e622c046e2920b1e5e063402484a7242211d473f890389ee2a9a0c6c0571e62482c7978603160237140c6873d0372060c10d8d471e364fcc3ef87e120222234716956d1206124cb418f330cd646f4a3e95830a6a165a905cb011b8a086c6a391ab1e36015c7988583214a182c0f581ab11d64fc473f87df0fca1f84022817b0a2e4014442911d111a4dfcaf795512a261494249856e96033c4c02b8f310c16086c6a3933d1e1a06b4b058819102e4474407901111224d7471695511cfe038c034936884372c0444687e1043637149fe9142a233110411743cfa926563433485c884372c04446911b00ae3cc46308c5d079e3c343508f3504363c6cb7c8f2f0aee180ca0e85a90e7a4082089c0310225086e1e78f0d0d423cd4580888d10de446c02b8f31093600d4236821b0c663cbc33585770c061cf4a0e85a8879f2c044459007111a21bc88c8f1b09360f3a88cc2eb00ae3cc481c80e52ad638b2580cc6118ba2c04249849b09323c6c79193411cfe446479a86a10d363c3479992b51b8a482c797851308e6190c31f916723794ad61aa82eb237a1424338873124974d3c81d520b80ae3cc49fc81cb0fca40aca0a5119a232371458084991e46126c78d849318c231749058f3324963cbc30f85130eb2170cac28472a4972c0424d8f1b09323c8c9a08e7f00ae3cc49fc85770c06072c3f2869f20563c342d492498e7a5b62905cc6118ba5be479784d1268239fc02b8f3118c231749fc8aa70fbe13dc802847308ea005c24591bd0a6a4d3c2ca935d1d8d4466580849b1e36124c6308c5d06aa40ec284934f21db1d3c8104b0180ae3cc4852956d09c23cbc3048f351602371463cc75920412c0602b8f31214a13843048f352ada3cbc0178b0101660b449514b01805e015c79890a509c2182479a956d1e5e1f8c438821b98c23174927863308da3c6c28986430c7e459c9cc40579e52015c78d821b1e46128410d8f2318ba318426794a7112b117400b924884372254763821b0fca40ac3ef900518c2317458084930932351c024919f242246ac23a93790c8618fc73f8f2f09ee142436881b5187215f42d585a7079a1cf4307873b0eda3cd2580c21b0fbe2c0463c8e2c9603086c3f0888d214a135c94f8585274a3cba02bcf2904361f844468b0121da3c8c600805726c63cba63cc879200e402c85e96b105de192c79984d50d29015e02b8c5d2232468c6e28c7901e143b622f84cf096e086c3f0888d214a1614797936b1a8e1844a3a4b019e52086c3f188711cfe2c0422f84cf096e1614ae194b728312c0601f8f2904361f8444687e310e242946308c5d1e46300490593df249611ac71686011e5e13dc26b8585256a170a44ac591112a38b426b8205096e009c87681a4912b3ca46ec8f23112a39fc2c8821b0fc61f5c3ef900726ee019c80581e505de482c78d845d203e3ccc81a8f0d05be4a141658025047a08ec1eb83dd033e2c04b918d4696030b7c6308c5d00924cf490a837f266a46ac9158b00a4173ca479187e1111a1f8c43887df10f2401c852803f18024f7ca218c7d08d9300e34d86a11e663c341888c02a2db575c0d048958b22225471695ab040a135c876d29f096e008c07082c1061922566ec8f2300ce22526ecc59108be55d244ac0c30b22086c3ef900700ae429406381e5277e03b410d87df200e429406381e52b123cbc2c893bf1b8a406417780c300ae484478d8895096e00a494280f0912b531cb5a8f288437086c6ec8f2f112a37149fc803b005e4cc244ac21b1bb23cbc002800100ae42948768ec7260e38b407280e31e1a351c0188e7f112a3c4a876c21b005a45b40608dd91e5e074473f80311e5243b46a3516d9bb23cbc16895012415376610d8dd9263a3c6c172916ca63b00ec905c2e51b89376610d8dd91e3600ec01f8dc5278639fa6ecc21b1bb245b66e2802f28f137669e18e7f006251e210dc21b1e5e37646e28f2900ae45b405c867118c23174905516d9e52318462e916d24171d4c3ac875b22623cd49c9869b1e6545b62c2916ca40f012c96a5161ab0619aa6ecd3fd0161086e10d93b91b89086e172821b283a3ca4308859900ae42947898dd91cfe07748768d47100605a478d845d203e508c2709491112638b440e80e5045e454e21e8f0ca1db015c0748f0d214a4dac79194271e36117480f90ec8437086c06080431a8d37667948057009603040e88ec7112a3c34072933d1c5a351c9d684930936376244acf290c22015c85291531c5a038c6a38895111a1384a3a84931bb122568b08894a2a707a466ad6071032205c3e8c80f200e3ff210dc0c12b1a005c0258f1b1cfe4d84249849711aa3c8a02bd37b1b8a086c78d80571d8e1f448a993f08fa3) (ReplayFast.packedGroup 6 0x12647c5565b838e06b477d50938e0e1094b2d4dab826206026d1c1e32cc607620d9d75f0366368c0dd8daa836706cc849575f839239ca087c37b0d72043abaecb2f16661e3c59b46b5883e0eec35a844a9813168c2d08a108d6b107c1dd8c0906f21ad4b2d823b06064a12039c23b00e60662badd5e51ad154a67e18dfb1b0e39746278fae98ef16747ea4c098776107c225823705b6302496286c898130eec20f844b181231dc8d8821498ef107ca3d8c770c3a54a263bc3bb083e112c63b965aaa53107c1dd844b1812480c1cd823705b654a49ed862d042a440c6ec84b1026a05ec03d5759a37e0602604cc090776107c2258c77846e0b6c9624c098776107c225947b2cb61b2435a93db06f64374ac4904d05b6164460487b50ce130261738b5b0e0e1c2c56f8cda96b72d6c60a81c718112d6e0e281c318ed2b7e56f975916b617545b257598ba617445ae4adf95c22b7c2e78ae8aeaf01cc06c57558766227aab8c491095154a61dd837b03021be4a944285a632564209ac1352ae10a0614282809e270a0c0688f12ae0f124cb8353efa7de5d3a5f6c1f30aee130430887ed11722fb406557538912122c31582910da248cc2ca91bca367013c8d9575183aa4b52ba7c49921a136fe2658dbeae9b016ca6b56d183e65b42ba5d00925dd4ade01d92b725dd5d2633b94b2ae8f0b8c8b882370cde19c432286412dca1ccc89886d10b2612da95cc035257244128abd3bb038a455aba2c2eb29fa47be00d91eeae87010c07180bcaa0707cc83c409f89b201a4366809f014232c40a99502ae83058c2b8573f898221b4438900710f2223c9bb94670ba21382b9ed0690d255bd6b7a82ceae771674234573986120b2a3a6c2610e990a06140802aae6f1b5c38847698d021e3420d871112161da2b9ac5850eb252842e384f7034e564a44ac4cf294e128444a573389fa50aab98c1a725a95beeb7d8126ae5f0a0c19048358df609d217dc83505f55c8626c84b6a2bf1d642e542578c22457c9d2424f80660202003c257000e093ab8fc739242d5c6e02b97199eae0a746c346cb8d961b142cb571383e607a477e570b8e521d92b84c8e112255b561248056ad770e4c1c282b4ad3f0b949e1568783f22ec2b41c4c10fa2553263ed59325ba1f8463e9682ad0b4ddc9d596eaad072234b75567d89aa4a7a477c0e311dd59d6aab87df277559ce0d5967283ff182c01d81feace740443ef947ea557019ca865003a556400ca3151b78b2246da8f8c06123e1595604188d90fa931f63ef8879200e31f2b24c607285515fe429884b0bbe22a42bf852eac531454abf55db804a06928cbc0a5014201b499a431f863e3fd2631cc6303725262434c79d07ce111443491968e9b0ee4a96474b8e961aa43a655c386be0ee41cf5237885e48daad0c2612a2556663d29090ab0b1e545f2557987ba0b3aabac4b30e75559e36d90a3a1464d92433c44510ce4d92aa0c06725de401c44584932aa15436aa893ab25dd53e60b492dea9db0b94a63c0f3207152d616e93c2a91703d49ec501b80660a7480d54798092128c03780a2a8870a7402b514f83d6453a1c7c055071d50f61f6954091df2e5c477430d88ba0c32a13c7192cf9508e0289654905b041441645078b0e141a821c5932085499611b968682c301ac0b0515587664992408c15122a906d60da88108193131c06451d189aa474293fc45d24fd43f605690fca7970df49e5541d8fc24b3aa0dc1691cfd506614e802f259e40043f1800b2a194dbe83b93f09b7f4dbca6b87df1b7d44562c88205222950560f493aea7fb00ec97353f7894a42ba9d7c4c100b64ebca3a414580ce1dc426a86970d220bbc3258144a7df126426185832cea23ac3ef85d12d3d4f7e26580ab200e212c00692eea29f4d7430581a902d2453a9e4c20707ae56529dfc31b040a33a294ac4c125294ede24a96d4a6ff129c8c747d1911a1f44445537b83d22b829b6c033053a02129b4c2e50ce54cce23688b10b514cc6611970aa63b0a74a1e529da1f601d494e521d806a1f5c438921d28754ad60cb82cca44b1844a4850b589b242d2905d6e50ce547c625d8499276d472e34890992311451e2848474a1d7124c89c50db879a45c285ad0eb0636008401184b701be480c16750a5846e5b9283cc4cd26d940be02484a7013d3cd600c91f09e672a241998a709e63072c81791ca9e5f073c0bc4f29a01642d4a334f239d923cfc0fc8e2e9e37109c1664f13885a0c82786c41327910d2601d8349016d3b1e01d922508e1015e02b8f289cff07049aa4e2d80ce4d326e2c1f9240a400c9bb4d47a6661fb2630c58b03a61712580d5bb038a4d3445a80010fd24ee210dc1bd20f23f820c6c1d505d6563202bc21b1a8e06347638b010b16015c6e294d303aa03a478686a11e6a300e3ac914680af086c6a38b0123563c6c01d818d1d8e162c6018057111a1f840588fe1034e436c73f40578436351c58091ab1e3600ec02b8f310c160634763858b214a1384b4191bd1e661a6c79a93990136493c27b8e7f0c660d247f04c0380ae3cc4305821b1a8e2c048d58f1b031a3b1c2c587591e6a3c4c22081c327e21f9488e95e303ca07cc6018e2c9603086c6a38b0124223c6c6308dc500760634763810502f6011402b8f311e5e180c2bb93b9038a0df43f28f232056))))) (q (q (q (ReplayFast.packedGroup 6 0x378a098c0430181022e1ba83bb01160e4c225410f924e0cac49140eb92da00aa045ce73011654ac0d0976b0846102cbb4909306ea1ad409b83bb01d654b411f8131030e043c35481f704b21e1428282c709fe18f45728b6f16ce174c13282a28c7b04dc28286a9058e07dc36c8add16b22d4ca8d826512222bd447a95368a0b2d4436c8b6089ff296c36c8a62830f1ecc228410f86ea03ac098908d1ce6022ca9581a12ed6108c84986b5021e061c0bd80f488f301a406c425d8d024f8212cc37508a1061e52f976d0f162952098c7b508a1043e0d08e73011654ac1ba8b61021e1e14228410f83425dac2118e73011654ac84986b52ed203ac1ba8b33077654b48958ae516de174c1dd952d047e1d34151879881d704dc35a90932ed6108c0d08e73011654ac1dd825926e6043c075818716622b8c5b58b5316ce2d7c2e981310601061e075810f1ce6022ca9581a12ed6108c84986b5026e07dc0c3975d08f209743c38b60830f04dc0d08e73011654ac075818703ef1b5c3718b54830f04dc35a837521265dac2058423034239cc045952b04b2043cbb483bb26e6061c07586dd0ece13fc28281f70c7a2b920fbc137105e2cb40fb8b56905f18f45998b6d0e4a546c2ce890f116e1d1231ec70f060223c459a90c92a4d14165b78b3716e22ba457e86fd0e1e0ecc1ac872504f623c442a884903ce0f5227fcae715be1544417827b09fe174c5b78b370dfa1c3c1d9835911e207bc42444ff826e2b745728adb0b3a1c3c23388f911e62314847850509fe044435894e9047e18f2417cafd0ba62b3a3ccca630f170c0453346dd87762d445978b630dc61b743b3c261056d07de5aa81f715e91b765708b6115ee07dc5b2447996e22b9c5b1830116d903ae08783bb04b24dcc739808b2a560684bb584232ed2424c1ba81370dde544c1bd85cb02f6159c2a984790bf22b7c7cb8d8d1fa22d2452c849701d6427c7da4187961a2b4c5848b19162e2c4c58886e30ba61e2ca93830112222c54451953f0aa62c3a087c3bb04b24dcc739808b2a560684bb5842308165da484983750d6a04dc22887850f6e061c0878b0d15a62c6458a8b130dc61b74575953911e24324a9385d50a9a2c3a36ec2612d760254528410f877604dc2059373030e1b745b58b5316ce437c098810e83ef1c941ac81f68dbb0eec2059373030e1b743b38b368dbb1b7420583590ece2dbc57486fd0f322bf413d83b32a7223c4424814f0a9a2d723ccc2612d76025453347678d02437c488891311ea2384352832b27d6298c57c809501e9061e59a8b71162e2da45b687290d02061c3b245fbae121a92180c78f2a91096635a97690595061e9a8891082631b6436f8b6c821f242c387408b811643740988dab0df253a402390f48117061c1ba813708a2022c3d9975a8117061cbb481a11ce6043c1ba84510f0a022c9e18259026e5dac20590930d6a187c2e58b2f16ca1d34394830084b3061c09b83bb0c0217ec2e54187877609640c385fa86032d945888b5116c22bdc36c86812cba54e2151cae516de2c5457c951b0d0209ec1958911060220bc06182a300fa03ca163cad7166e2ccc2e98767122223d49f5953716620994577425986ea0964228425d8f321e2c5b7425984ba05ec12c41f784f61bfc1d9953911e22154864884907aa07dca93425987765da41ba86b515e60ad412c8261058d2bcebb583bb04ba04dc73997732c860684211976921260dd45798b450bf2154c3dc4b45877604dcbb98b4495cf2d8c57385d316e12d16b21911f208a0de4a8986b901e6427ca2e4af38ac615343db904501e6427cb318b45169e2d2c5798adb169a2d1a12ec6b522e653a2045c3bb030201f41bd86ef0da653a4026823f2936030405d825d01165d944b2897912c209ec38783b32c215dce09881dca1eb526c8784e73aed21ad487a81311ce5526e130949b01795db652f8a4b0ba6299aaa4c70f1216338287ad7690d6a5dac21190f483435dac21197690d6a069c0d090f5aa9239ce87a94e883430dd40d084510c3e596a0d0c1a72ed6108cbb486b5026e0eec0d095491ce636e4bb685caac87524c9b9958c9dc3590c0e381ad1dc1590e7b281af1da939ce0d381371ce6172c35a976b08460684aa4965a9ce7069c1dd85fba23e54b20d0c3752ed6108cbb490930d6a0eec1bd86ef29d2060402386b9026e39cc04b808b293615a40d088e9213e03c41dd837b0df243c4a7441a1834e590ca7481a1021e063c060825d005612c425a85fa9ce753a41dd8181008e069c05d81a71ce606760ce9771804a0b3abb7cf6f039a06ec7384b9d973a168c5d0576da1ea54b2bb5c3750776112abb4c37507765d9e210844aaecb0eec09a802b29d2011c0c0412b88460842087c3bb0256043a3c3c78716c936ae1dd8daaaec7191cac857599dae49945958f8b1f2e4aac7c052659bea38049558dea9daf024c6ce8b2b1c8d39ce0d39643031d171625a85c4836706bc70e418f8366063c73981cb1dad063e0d9818ea2c7458c7b7519b8baa527a1bac3bb06ea0b7c8cd4375a4ca1be41ba83bb2eb149961dd86b524ca0de2bb0ccfd093637d2bafd6950916134422a575b8f6e172aabed75b2afa36f2badc1ab03863b625a6c3b3029e175444f4b49968a2d342ce8b48acb7596c76c81af1ee1598eaf2975b1f02) (ReplayFast.packedGroup 6 0x11c191842f0b1612dc28380ef058e4712283c4d309510b1e2f18647008e10bc2c5853d06460064334804d2e4a0b1c3a9875903ee099c190839b070e532422685070a922f7c7bc8e0705ae3cca2f1c647008e10bc33497250ea60e5ca649043095110be334801b2dc90b1e3a986410de21c142ad94c922ce153c27a41f78cd25c94217849304d6011c00e86410c8e19a4378863303ee0b1c29e84b30e0e5d1a29ed1bd09510b1e397870700a2013400c9091279e10ac3ac87a92cfe07841f78f670a7a376a0fbc707058e07dc25b453d8eb21cbc3838051009a00649e7842b2cfe063c96e442f885e14f491b91c48a7b19a4b92842f0e5e1c1c135804704ce190432386690de25324a958a9e885f1cbc32086690de210bc3bc87712e4a48f2217c72f0e0e09ac0238267009a005c32086470cd217cc2f19059071a10942178c2d29920d2c29e80ef169517ce3d29067070a41622f1c7a50f521d6400e85e30e0e01440268b1f06c23fdc8e281e30be52d2e53c8a8b15322ac48448aa2963f191c33486f128992a7e397870700a2013400c823f153e566484893cf08561e143ac87a92cfe2c7a54fc051008e013400e823f153e1e143ac87a90f4a2d2a58fc1e1163d2d2e11f91c52a8a164c0f08ff7163f063c5a583ef04262c7a54fc72f002e48f4834840b070a10c4217831f20ce0d2c0778a99153e2ac45518a8b07d22feaa95d663002e134424584ef237914f624983930ef2196cb31853d091d48f69d4801d0e0e1df4163923c961f1c2c3988b0eaa4f2e7c23b51b988c646e2187c30f17f1546e253804908ea4c7c284919f09664d3c1ee95db2af15456ba58fe0a32f01242539196a41f1704907550582364f82a1ec79b287953c6210833f224d0aa6b0982a8821301ac0844713876a420c38940df8846108406f47138db21c4a44bc4e30e92225c281549b8f662b4aa2ec2e900ad50f62ce874aa0bf1e741998444920f417c47845a3920e50f2280c5a30a010d061df8341089551462078444a833108419c844aa81709f415353eb8a26172a851c6db0f1e428a420c84127c14bce979849087031c0c1c088a70a614c4e98980e0a7c30e9ca9853ab823e04644a5537b92c2259c1248974920f241c9a8c8f526c9210682f8840a4cb04dc9325333a196579a147c691051e1a5a982c6470cdd4b2e01c82d901654806700860703ca024c6e98ddb299a071c40c911d2236224491384f71c0212f49d2920109265c5c6f152818c5e1974231802aa40337d470084bd08ca18440f293a5092604dcbb0947d012614946e991dd8f1622fc40e9183a99a376a895c577098202ac3088bed283e19ec33c80cb2a0a177287ac40f04f60eac98250f18c265b4a3f5c7eb287543a63ac944aa1bb3f4477d92cb1d69430e34d8eeea1271364a1f913122ce5c82829c5890b914116252865529b539ce34d8f6094c713dc53144898e161c2424441b18362072476c4dab85aa5062658c389070a0852621c11f06dd2e861c2838903220842287d66522ce143c94085c8973f4de4b3e4b9d8752559a5c9c74f0eaa44c25b8c49b10eb00d443a4b6f84760c4c1644b6dad7641d25b5c2e509b20c6c16482cb004200a40709203096d2da61728673009a447c8e29171046e43c418b938104ea07441dc8b678dea0dea572c29d00662b925b1c04b03a253c499f80f296c312ec24c93a496bf19c4337873d0c664cca5aec27b06562ab2345c27f0d1642c25acc35702960ed437e827b10a623f4621468f884608522f9c73329921f04ba38593021a1a3c0cf85f308552d4e26080c7275655325a8c87310e240ac44790e90b492d3e88d93cd0b512d3627b95589693074c2c59589105a08525a3c5dd168b0bbc59bc75f0d2d2cce16f92a29663039499d4b2f8932499a596c05b098200d424d95529633126cab688792dbd2c5eb72867095f3074490342bd85062be415e45f7892a21b443885f7111e1804b754b15894e03ca589d03718152c460af8160961f13bca644b0d8c365cd2584c49b00b648743f7945695fb45c411b864700aa567a57dccb104212be61c2832095ef0b945c9448d80f2195c2464af585de2bce17282c895df1a7c939958095d718cc9274ae785ca5d0a572c05b28761fac8114ae389aa40ca56fd40b01b52b76055969882e701440b945018802047c2804adb883e1ed42274ad78b76483a569c3c32141245621692009213138c08d8502883b175420e919b2a4e229c48a489b8f521132402c14100a6014432447cf8dde54520afc15f28a11d260a581708d5b052c271811b0a5e20140b845018dbe0dbc42287cf1136242428086ad0e912b3e8488670906f039441b4aa183be04f254dc66b14cf0ba43244a638c661ad252dc4972de5296624b94b294a30bac33749138aee180c911490f835607a4525490d8ab615543e1490ba68e5c1c8c1482f81ca40e23ccc90d22091e2e3038bf08f0f024465f477f85de515a3b3ca9b07c22a820a4c4190292212236ec05b23b91b5e22e84630c911ad601d90c308e118f6230845d0b8e148a282c73b226113fe8d3905288a7108419f845288f31b64387440b884a1dfa1bac32f1ead0b1e39a9024854706bc9bd42598846108423c41f7899e12a20d0c1f7034216842ce8af483ef2e7c5d0859f15f506865ce8af6830f12d40154137974e)) (q (ReplayFast.packedGroup 6 0x307400183251bf60aacb1594c90c8e378c6fa936b1bd618cc0c38d9d098e05ec0288c1d18325534308888d11161f44b42886f200e21e46de81e508d2402ca3390bd020a565427b82ef0a4a192c0a090c507b6058413284ff073d061e2c7871f26d637ac2e68c1b182e024c26b8dd31bea184425d9363111a222c449886f10f2207423684690002120c2428525230607940a785ff20261ddc3268e048007191c6f186331c020d946fd82ab000613dc2348871111e55b46fa40038a1e38041b28dfb0556191c6f186410c8a024c6e9806902f601f43198df52b6a001400184bd274a37ac44694e7101e09941b640038c6656d400280030002181c2bb80510222115c60e8c1b182e30642619363111a222c449911b101e21bca0f8879103a11a4241848509f613e429285290c520db4132825f1bb6071c21e94cd2c1616a411781e50baa36f439f81052cfe21440c3802b0f9a13d40b89065076226a21b6c805027e04140d393171b790d9632086450c8e145c1b2836c8a1f36740bd86470a1d0db60bd8c1d1832459c98a8e071bea0db46ce850fa4ca01bc25292f486db024c3508dd286cb306460e832502f6191402886410a2e143c8b3809b0c8e1d4c2df913129925b9c0838805263201a49328d9c864b145cb1595232afd0aae32382ab26d604da155ce010c8e124c0bd805106ca096c15782b10556374c1b68d9d064a016497a436d892630640348df5026e117ca3e8c0b02be3fe49199201063d0c9630381f3064a4bba1b2d4e7026d0c963f8911d230509aeaf58e0083ef0d9408694c8805b0db40fb80510c8e18cc3c7802d1d6a3dc40e4865c805b1e3c1b681f700a2191c319802d1d324254a44402d8f1e0db40288047009a00b4323873d0c6609ac8758d69064a3e2a3c7c1f700a20134323873d0c6637ec6d68de31bb613f40e682c70aee09ac700465d89264b747c845eb992a072c84a426b8cd2191c023836d2e4a12a400b84cf0a6e09ac24845b1982a58d45fe453d851e41ac348436d83ee014402686470c660db46fa842f9f863abc9698f8a86db07dc0288047009a00b400b86470c6614f41b6842f0b6236b44018de28b630db421785b111aa308c7c045b189364b4c84a92dc8a7b1cf41b68325085f3e446fd8eb509365a4496e4325864a36b46f18e0109fa442c24d860316a10c962178f97064a3a62217c49b25a611b46128eb886db361c67e8d6925a6349a192c1cb12250b1ea01910a857f005c00c853509ea12cc245426b8e120074320836d096e4f942c694c883ef1d4c3ac801d0032190433481f727260b1cb9294c904cf427461f41f7857e1c2400e86410cd21bc40fb84b72e4a459a0fbc1f7057e190426893e9238907de15f826b0b6210bc13387530eb207dc0288047009a00b432086470c6619742f594d9051e12e429e878f15550afe13585b1085e099c3a9875903ee007432086470cd218cc5638b4b057e12dc34885872e4a0b1ca6442bf80a2011c0268ab9096612e40288047009a00b411f8aab002a236496e968d0bc62c3c15f8e4d195a0c9215fc4b3005a0afc03085252e825952555cc19183a33f46f582bf0a4a42742b4478fade64b74077968d15562acc3c78ab08a7b378c7cb8f8b1ece35a47cf8e990a7a3e025a5c2670ea6005c334848f0e165c9429a94c8958f099c3a980170bd6123c38585350f0e53222f5c42f0eb20144023804d0c8e17ac55ccde31ece3a640e48ab88bd7011c2178051009a17aa2f1c5e3178a1e345e1426b8b6210bc13387530eb209ac0288047009a007401680190c82191c33486f10c661c148338ad307060f249379167299242742b581a7096e30fc292853515722d2cb318ac7176a2eb45dd8bbd02361e8c75f4b4b8bd62c3c15f92dd1bd52c3e67e8d5f2de60b5c6aa42bf89720afa55cce471f2e35a47cf8e991f02019c0b4860d25f517ae2f58e4d1bd635d47528fb5153f016ca8a45eb892e33f468a8d271b1a019ca8a45b18b7e0074ab7801b003219a42d885eb17325b922d8c01b0cd25b9421780190cd216c42df90570346109c0cf85bb153e08540ae84f4953f16fc2d887530cd2513c0d1819f2992415c213839d042910be133801d0cd210bc25b956f2e4a16d432086f1161e459c2f9c7050ad110be3a987590c8219a426c9725085e0b1c84e442f89b2134c26b87530eb210ba283cf7905ae3d82217c647008e598c25984b900a2013401680190c660b1ca6484f50a4a17cc2838f791f3e10bc75f45f39bd633f415f8de28a0f598c25c85071f2e3e047c58f671ad23a6429ec60903925d3a283c46d10e2223c25c92dd034e5a3cb6291b4858f330c673869b19c9099e023801d0c82191c33486f12e4a099c28384b722ce57342544267809a011c07686690c8e011cb9287530eb2099c00c85f30966471429e82c70b76152427a8a9f29910b1e32380470be612cc29e8641238a0b1c00c86330cd20134028972509261d4c3ac8267005a2a7ca64909d24de13d40d385250a6a2ae45a592dd1f012d2e1778f29163f38dcb798e4695732c7c67e8dad1b3a37ac55c95b8963f36bc67f8ded1b3e519c55cc87f0fba53e254fc38b072e0e6c190844f06a51de63c68ab88be71bc43348647003a011cb9280170c8212dc58791672b7a12a22f1c7930f3e2f1a217c1c925b90b1e323801d009a) (q (ReplayFast.packedGroup 6 0x28b2844c705096a1bbc898873b192b107c8184bc7854e143c3c489fa854f143c153875f19292ae650c8467146d0a9e55c9089148a143c231846108be4894a8386eb20de269c8328a3d23060eac199827d13d61c042a5856506b21034511895b0296212441582a70ac22f1a912d0891af2143c51b91830ac2282c23385571431481613996d4a403283451c8467143547fe22e845f2cc526364c68467130d2ae655c850e944f119c51351eb8df6148a8dac9d5023e28428d6d3ab13a2045c4a851a9a18a1e4c4fe46bb8dd21aec72551838f3a1e8c516514b9842143a862c7a30f2a28c23e8c7a30fa142263ce850ea10711747c85059961e143a5fdc029003a1bc45fd504389621084b5e4ff9803a02ec1a280c09f7f17b48344e618de251526bccd790a1e11747304fb3942e1e3450d4d799af211747a04f95a296091412389d69e6727ec287845f161e41bc3cd89f713e611fc2a589f0978f2f1c5054f298e0a118c258873323225b82777c43120b13b9e22e8f669cc31a847c54e51883e0b3a725c7070e5e44c244bc11b112d37be2ce89729b8f117422f8099095136c637586489b43159c04e4d798f0e0b7c1868d3b09625d1a69dc45d19252a6e231845d22621cbc54d86708d770e0c35d90a09a57117422f8a3d144611fc7c04c13896a0f0c609844e996732cc5158797145933ae22e845f1f0e12647be4cb38f361e7c5204cad80525c3a610cc210f2a1e845214c958f2a1e745224c2193fa1e344fc4bc780fe256a587cab913f61e5c4fc4ab98f421e7452047d18f4228aa287c7d11c0e1e1c587850f178e118c2588fcd1b2a339c611867123223f5a428c1f325c9143e58787d109623f340488f7910a2308455c8093192a5d1c2874ab99f9a11743e888511bce2f1c0148da100ce2ae46ff8cad26c52ae63e88851157236c47e68da108ba379c24a80672a1a380c5e38029193a145cb72957e95731f444288fcd1b4211746f3849515722f1c01f9234995b222c80391ea90a321447bc81c31f9a2f1c24a96c8992b3d845e38f7908a25c9a63ec6f7126530b6b2892f1043e4812612d00710f25ac260cc067256d3056854869497fb0a1c3304bf7927619f44a04bc788be3ef47e68bf7178e3d8422e8f9f0fa24df47034bfb8dea09ca5fbcfcd17f61f447bc82d108be070c05a87e50fc244744468bf71ec2114421e892d01ea305434f8bfd01a2260c60c96eb06363efa60cc4df043e27b404b894c97fb10f4496802309622ff260ac45d1f9a2fec3e882d11ef2070c05a8bf71ec2114421e892d01ea1f9488e802309621a7c7d0831b17fb03844e081e5065645144cc84df013227b25fbc2d1016a1f7c43c845d0962117c0498bf71f0a35b408095811f42192c8d64bf7816a1f8c438845f00765a6c2368633016a1f8444687e520562fdc30892432b512fde0488c1526622fdc5fe4c1588c612c422f8cb324e23eca5fec463096249c46c54bfb8fa2381a5e3cf790fa20c8c21e845101e224b23e8c7d11f992f0e00e933b08a12ef637d837e977727341f689e095574c9c4f747d188ba007422f8aab1ec24cec99f933d05d603943e88f851ada392c24c8bbb1d3a4d1c0b48ee729fa3e54018922497774f0c0e88f95275a3b9a3e8caab1ec2007499d80e505d64cf422f969b0fa2394468c803500c22eec43b88710fba223c96d93631c324f0c73047d195563d8499e845f2d3613043e88d79006a2eec436887710e2401c3ee888f218e4b7c10f94748fa313045558f61267a0bac00e933f177a2eec01a803f1a564f0c0e88d8b1a761f449b14bbd88be5a6c033950d096a12c4436887710e217dc80387dd111e36449bb96eb043e516a5ddcaab1ec24cf4175845f2d3648d24d7cbbb135e0fa44e64bbb87c60f844d54bad956226b41ff89ea95630fa41f689bc95570c8c048869f156211447bc8bad005210f44968aab12d602e433786710de246a48984aab9ef2117c0d681c7037e2aac5dd84951dde55947d94bbb88ba3b9cab28f94975b2eb4191845d08be3de4228843d125a27b4254805701320bb44cc832f135d2eb6172823f06192d46496893f07ee24a2558c4b115612d2e008824c9683125401d846b288221b41939436966b125463e93f0961f117c7de4ac787660aa255cc45f1bde12d4258973f0bee380a559c1b127dd2ac6a1f8cea9557117422f8e9d092a3aa24d4c45d08be598cae748d98d3e3f7a428c45d1f3d201601d82d723fe02ca3c7cfe928c119760a583b521061c422c7cb4107c20fdc59a450f9ec20b4c6e344c3839205e2135c51328ed061e6ed80031b5a30743238c190c8218cc0df81870e7a130c6ce8df504d637ec3ac87531c0e1854220850f1b7a07640f4822d213a205c99190111c01143e60e8c192992191c32081f704ce410c93244c3830e376c0018dad037e191c32086450c661cf460c8df504d637ec3ac87531c0e424c163c69b1c0909ae6f184fd04d612ac163426b9bea378c8858803284a21cc67e813720564dac13543258986019c0f980c705574be48a24003983a191c6f18c190c66000c67e8035055637d423695b510e23804447962b064a53246fd858f274a2d8425f8deb237a381227fcdd306db1a847034365838e44920c3c6410c8a191c0c342ab8006191cbb08de284bf00d424d90d6830f515433840039832) (ReplayFast.packedGroup 6 0x1e1c3cf86d10dd224f219dc0a10ed23fec48f9049126a053c21283012752173439787070676118c23087870da21ba4baa893c8ed30c0428780a112821e34932893c86030cec0508029003a008c01387a90f6a1ecc4a0950b127a0ecc36c810f0ed20c04493892b06c22e4c44dc9410052009c00e80232a16043c25a84b1220650fc231845f1fde1c3e5fb8cde821f043c387433b8142248c19d926317fa25045fb889b19c62ab66728b9291370284287878d213624f219dc923051e410c19d83bf1136028219dc4630962117c19d8c1493531a049e545fd871a112a109c49716a1043e2e685cf289e24d2050c9a9021e0a9c109801d0046028404e8aad19890cde464867d0bf9043e08783b7066e112c1ca808b18f9418633593730ce1417e4fb89d907ee417a5a8c4951aa124e601d932a8bef1b6ca30410f8426043c014801d04e624e402b410f96a2084c2fb801d004626a404e83c1066e112c210810e96a32d4463e4cc58ac61f0a4ccc999134d2d4619b8f3708be2d44893839320863d7c8359127084a2fda63ec21317770074011893f813a26a249cc213124624a412489388e1f174c48f428f803a008c258802708be0a3c94086908bef248c199892c842719ac338821307724dca109c5f70ce20b0449f866b1fe24fbc109870e9743118c230835f2471241e4a689cd13f227c4a3b89ee918317b45d04783a7562eea387c3a50f0a241c49642138bee0a0c19b92c7127e0e943c2823f0cd63fc41318265127a249410989288ddb1c1438387ba8ca759749b245f7896217dc34b8bfd127e2504493893b0f12437c48888cd11ea54f449c8ff1127a4d94494861784ca1be436b45f78bee109415387750c2e1eac49f93c51259185e38385f7071a118c2308425054e1dbc3688773127e1bb449345f7927e0e94a4487af0f5a0e943c287070962008c06e84b508ba00a400e8027124e542c49e86d520c22ff43c1893b0b9a1db433f827f0e1e23c447988fb119222dc460953d0ca2194c49c86ab0c2e137c7348f9d0bee5cec3a24617874a1e142318461198a185c368859d18f9418623184b108be30523c1c6d5074a1e1422e8783085624ac5fe893b0e1e23c446488552a7a24e4830892504c6560a5fec46308be2ff29e2c927065a103c23184b108be24f460a83af0daa0e943c2842b12560f9c9e25489924e1e1c49f83a50e0e118c23094890ee21db4368861d0ddb24b419683a5066e12d4014801d0046009c3e1950b0d5a1bb449d85c3126619fc2ce8f58a913249c496832d09620cdc3568695085624ac1f38f36a8ef046c32e547180523942a30c3a928e24d92a27c46108be057429f5437896a009caf381a4a84b0ed4388541f876a0eb44fc53ef8dc21b544ed4adf95be0372717c42722e1241e49e892b075e1c4420683e7120d291671784951c650a9e15383a513f528de1d28a3714894f3e22f95e49fe336c46d0c2630ce10ce622e845f0951084e1ff8212866f26a4049833908be118c8548da1066e19c26d0c93b08ba0074258845f124e1a5433f8f9d1f962abcb79933b1c0921a6206886886730ce46d0893c955b00740118aac867324fc19c83a512460c8c38686d50f763fc49e743399b420ce449e4da1803a008c4d48aad9b42028219cc3a508921e1449183230daa54e447c8831155a0ce4493827b279f420403e89a8955b248c014801d08be24949e78057155a09c413c827d20d624ea9e7c23f048a091c494959112713fc6231845f04f609f44938ff112751a3e0a8868e8ba3174451253cb8cfe28fa4e2c67d13894ece3828a16a7570fdc1f389caa6fb0eac9be539d87ce27a29bec40d07ce417a9acc40d07ce11124ccc99707ee26626d8c46308ba36c273ac03d1ce94c9e24b93ca8a0b109428251a98c0246a2991c035291d310e3738c42a63f0ecca9950ad874e42b298cc06f2ebd01ce1898072a5bf00ec236504589a2411257ec2e315f941861f8906091ff186447f526f809657b2789c33d1e254996374949a891b13442465263884a59121d2c73d074948f600d925aa46f12ac9ac523586c24e72910c49524c5032601780c898f70d7c63d515b89a2456a8f5d68129e505162638144a307181c91051518c3e58c2627c0c3189d39d616c8e74a27b115c9d945e78bce51f2844c4a7263d41660e0972c9f2b00c4ac5458189921602799caaf1f95304e019913c944f06a48a849a3838e5782356c46308be42a21d2d089074a1144356893d13460e94508c0291421268e35683a513460cfc49e4a11868a0b224d1c45107491ab63568557074a0f0c3828a371af2304c227838d084a44c437585612401092e7ca89a3132e092c4ca49f5944e2842356c3a50786143c51b9183084a113a1d2c2a70a1e48d482c82a723d627341d2856113d90e96153854b13e2155c4f78d7908ce27d4a838f33133215941d2894d00fe1ab28f5d06d20b116f622e8461027216f48f552358f3627ca912c45d08c21bb429151838f3628c26b8c49b1ae142263cb850e978f09fc4934a378a1e28dc5e3506f827a063a282c4b5072e107c2824bc78f1a1e245204a378ebe143c5e391830aae4894844923713ba35e422f854b0ac215945118a0b12b6119c1d38a372a0e41bc4d39235147942261af9088a46f1e24287523580fe11fc35652258f1228628c1c7890f26)))) (q (q (ReplayFast.packedGroup 6 0x4d6443288b70e8e50f43a586e113fe16642d089cf244a04e40754383860205440458a0313da1e8c28787c3066610444ce43018f0e05444f6808b14061e8c2879681172505460458a0302a20cdc18084250f520f141c1844c86030cdc1808151141a022c50187930ca6143a1e9c46308be19d433e8fef140d0cde19b80a0878b1ea4725850f0dd21e7c50441518142054419bc33f066d05460a8842501420074011912708960efc051902101e90cde50880a082a3022c25a84b102a217d4500833b140e283450185cf09621a4433e8fd882a3054419d8a0682a3283450583a5140612d4258864b02a215148a8869113fe19f463b415194161ee41d2408b866e17ec50483c5141a1e3428783d1075e0ed41d489ed129e273c3da85590116282c4ff815502a2280420e898487a32824506878d0a1e02841e889ed068e1ed41df8a0b0daa1c4447890c921be5d9c4e143d1941228343c6850f014210cc3dd871511e223f4464885520e60f441e989e306c21ccc2f689cf077254b4222833d238517b61e989e3141a12c41f989b1058219a434b89c3140a2ff43458a06888b118c23086f50e9a1b444d8833118d90f4e1f083e3139e1d344d843d188261e34222832d0662270c4d882c107a2278a1e2c3370bf62824014801d0046009c35587850f4e1ebc50589ed0daa0ebc38888f111e623f442a884320e6231435d8389070a0ee41e289cf129e0fdc9f0821d022e261407585ed118208444f181830e4a10341e948c581420c8c1a1833d1362270c1fd94508d770cdc2fd8a090d561ebc4f680a108c612c422f86bb012a42a48238a0705061a544e1832d0cfe3d7a35dc5fb14120cdc35587af13da0ebc3d387850d7627fc50586d508c6117438888f111f223244628919140a1bdc6d086489233117c23190a9140e54f47f389c3047e4f9a35dc94f13da282c3c28a0907f223cc42193d5139e185c33546ab8142143c3d089ed068e0efc83845fb866e0f1c2fd8a0b0f62419a2fdc3370e7a10467f8866a866f267419b8a090822282c1d287850f6e1eac4f68a0d0666104c19d8a070cfa114e2fd93d688230cdc50480a100521ec428786bb141a1e544f683c308a62b6c1674337933a00a400e8411140a490c50583370a1e1e843c689ed141a10948189205139d0cde3c287a72a76283419d88f1066e281a208c4110a1e0e943c68a0b141a1bc43c38e4a882326743c2841113da1ed43d78a0b141a1b548aa872111e223cc86488b721be270c21080a1067e282c3a38a0b014200a400e8023004e449c22580a3076e03d44e784010ce202e40754411933a1e1c2088a0b0f4e2834329cb9309621c24a1f8ce50cfa281a208c43307661c342318029003a118401180270e7a455437687bb11e623f4421907326fa278c39b906517421bdc4e789ff07ee4f8c621841101d64ec44c240bb942e28242338a348143194c287891d0176028449686ab0f423fec49e891f0aca087448c46ab8ca6143c05d892d0f2a2502329c91d014212c43d3893b0c961a44329835f17ee2ab2329c91d01421e9c4a08f291276192c499891d01421e9c3c284130d563ecc493872912522fdc32946ab9e521e1483789290d564d4448846ab9266104c79483af1276192c48e80a10f4e1e145fb892b0eca4d9443386ab11e20fcc46489250ca20b045e3506f9266104c794878512520ebc1f088669e53247405087b1127933161af86f50da124ee48e80a10f4e0cec49d44178e52105c231845f04ba1d9466289c0935b0fcc4d64a398e5e1ba491849f394725c2c4f3492792560b041968926926f1e1c5c94935827224d23e8c7d113e61e7c4fc491d9e52247449b5043a35243144f94f298f0e3ca27d9c33112493ca605d850f2d022e4c0504cc58cea19f47f789f6927f118c2308cc50da124ce05d892c923b02ec3d1892c91370074013906f12dd1c3e00e8027233917f609d852286030e0c2fe410f87160e5c22540bb803a226c05d8301014212d4231802908c2008c2588027127e1ea43da87871266542c4a0891d0de6043c66286d10e1250fc881870e998b12d401387330ea2068c6dc4bc38f261e34515493f978624fc2878793126d2f0e3c380a1198a1bcc7258940927f0c04499893f1af21e1c050845d08c2008c2dd86f30a46392c2aa90af279e283249fc75f0a1e1e342878301014211742308023178624fc7948fb30de6148c2aa90ae9e5349940504bc3860202842dd8932927f1e1c18080a108c612c449f85bb2766464249fc787003a226c05d8301014212d4013893f142e25bc2b28f29027a068c0c7493f9af2155c2aa93cf1411226e050801d0046226c3c38bc3177651ec22783bf127d226e44d80a10f6a24da5ddc4b508c612c41cb841f08464644aeb489ba08646d45dd80a1198a543c3798935241e1ecc44d893d02222464494892b124a0ed41f490a29137028466286f308c21d7c5dd860108c600a41b087330da2226c164520f8f26143a8dac0a1060246d25ddc0a106022eec8dac933209304cc63e4bbb97760efc1a0941928e1410e050830112821ea4397920f12653316180893298fb1bcc49a4c158de6392a5a8c4971af924d622e84610b82148a491d1b512e51da63c6879f14610cee231845f051e1962180c0a108c600a400e84610046009c180850f0ed21c1c397833b2a16) (q (ReplayFast.packedGroup 6 0x174437486eb0ce50e0e3c384b50962117c725844f2a2e11442fa8bbb07064cf42f6c5ed092a126c6b945ed96a23e922e8c0bb079242841dec45f011602ec65583010e0a028425a801d0046579438d8b93077a36c42e880a320c6157c98a8fe50052007495245d19fe202ea1dec45f011602ec6558705172619aa180c0bb0e0a022c22f8301077a32ac5c943bd8f0e143c05d83010dd20ef4382808b096a118c00e84610962009c22f86d11c96464439981a3085e410c2b28557027617b42e891ad092a39bc75081bb1d1917b64b5879512f910be38286e908c611843688733195a1142180c0bb0bca0ef405d87050116118c00e802708be1c5c65595e90bda050c2fd8ba70bd20c04319845d08be10bca24849525a63eba2fdc0bb223e36c433545ed88ba007423080270abe17f22f2ca37054e1094b5243bd8116117422f966301761c141af846308c21bbc36883bd0bca0de43e785ed04ca41b43a786728bdb008c83145e58176008c3e795a120c517468cc8f6e8a03276c50b8a410a0225e22d0c9a5134e265c4cf8961209e1402226c961066625aa1c6d0750f750bf61c68504817711343c380bb0ce22e4c045845f28bd02ee05d846308ba398405082fd089a1eec1a280bb011647fc2d083bf0682098c8fb45a181421eec1a28029003a008c05194f11ca2449a226c2fd0142143c610844d068e1142226c2fd0a1e308405d8a370de2118c22e86490cd2566c64a9170888b0bd401d92c8883f2f0c3b48a42878b1f443e0850e817702ec33586f308be022c655846308c2517c36882fd078a107c2dd87510ed2143a20fc45f011602ec33586f308c2579417e845d0046148c831845f28be19bc22f8cab01420d0c5c9850f08a230821e2c45f0116579405d866b05fa007401183c5052a028c8319049289225e40df83c0878b118c22f89a5215228ec521845f051e19f479943c19ede12547b64383870628c42e8899287070e0c4c585cf13110e0e2e985d514390dbe051966282670f048938133083e1414a1b851503b902ee17e92010176022c258878d0cd60f1455583af08260dbc33a943f0d2e1114233973711e223cc86488430eca1c7c394840f070627441608fe31365111620983af0f1a284c23c88f121921d944f9871f0582103c4db89d706620fcc433436f85fa0cec045920108be0dbc799846708990f1617e92010116117c1e28467088a0cec799844d8cfa2852222c2fd051d0f1605d866b05fa48043c6850f0f6a12c4050836f0d2e53c42b9436f85fa022c22f833b1e6619f451942ffa3fe022a17ec2fd0cd61cbc17f87a715ae0bfc3d3850f06de0bf43d080ba85ff0dbc39782fd01160f1417f8c1513ea137c7b783e107ea0e0c18093b1044226321e2c7070e5e103c17e808b08be275c23389d1195630521b7c36f0789103e231846119890f1617e80bb0f0e30521b7c72f05fa022c17f8c15155610943d4850f0f3e27d42f2947b0add0bfe17f808a85fb022c17e815105ff117c65542fd81160bf41b783c5161e0a9c319846308c219c42268a4113f611149b283e107ea23c44f5897b1066416c39b906505824ec437b89c713222864196840f043a256c17f949f0a9a288a17fc5cd03e610ac33a82fe889b0f1458782a706ce11344fc83f708be0b4431980a108ba007423080271ede125424d8d5b0c3e3dac2d08a170d6a156437b8dd70a4602e409d45a1803a009c22f84f709fa425c746444d8dc20a9c1b386330142008c258844507ee10043c1896b0e6e0b049d880b901c2270407880ed06460d0c03e88471331111622f8f6f092a2e7430f861d1ed63dd427e910b03824d9a1e2c0a1084a1ebc1d28a41075211144f5946f224626f455883c4888b1ebc1d2846308c21cdc83290691f7e179437b85cd1322288c8868a1886df0bf40458cb30a1e1f0c1b78a2d09be28b421280a100523dbc22289bd175a0ff439b93db12f60644164899129e2087c4ad444586ce028400e8027068a449c222813b075615ca222c0a1068a449c00e80230b410dbe659850f0f86109417e808b01420074011844514560ea49b288f3108619c41a2912712a60dbc20085a112e50dbe16886e106ce18cc050845f1ede0dbca828495089a1ad405c8dd6889b04441d58922888b022c26f8444875712d41d544459966143c3e1842505fa028400e80231ede10041f683ff088a0d14893844d0b4225a2226c46308c2419437b8572888b02840148bad12c61cdc9d882c912fe53c410f894885fb11141d282fd084a1ebc22689d50ce2028400e8023068a449c4a5822512ce168605c8341014603d2226c2fd083b0edc83042fd85fa10744e644118df2118c22e841085fb10744ed841d088a0e943e18671074a1e141d786d50e220284231845d003a009c17e899704c60d0c32491930dee02544a581410446259c30f8fe485fb23f483988f11066118c22f833326fa272c16089bf04f6103c17e8fed0cea196482f444593ba107637c846308ba19c4208c2690c910f1683d89a687571bdc31e438393ca119c4f3430192de119c4ba41518de2392a09cc0d1059103ae4c2944f1401022e0458a0302a227b43d1850f01d61efcb40893681d705440458a0313da1e8c287968108c600a400e84610046009c1808a0b0f861e1c1c1866b1fe21bac4ce90650da20eac4f1871f07ce) (ReplayFast.packedGroup 6 0x28436d822512f6564c1f589a707ea0d147f280b9022217dc32e829d1b9e184435343f5800619c21f5c0a100060f8c3868cb30a1e1ee4212834720e90f8e07485570aaa02ea1e2c11712f10f0e4b783a3a35a250c08d8966866f41941674185830a28644bd859f145906166048def12dd03a6001813901d1054625a8027033e170c50c897b13d628b44c8818513b903a6001902101d2542405d8493084a000c25a801d004e19ac8a081510b860cdc8938140866f18cc2f492dd1bf636b427e81e312dd05463d7845081d3000c0508a3702a21edc05d84930ac6371c30f854901d219ac3388633204203c419b842106e20dee2f492dd1bf637d482c8dac866f28dc3db80a1004612c4070842306e245042f48fe5066d03a622e845f014212a407483a286e30074013914102810cde4bc8961128625f44b3896512e2106c5ac42fd812e12a20a8c003146e05443dc424b871245720a8c003146e1c5c001815107860bf42254151800604e605083450ce1000e0a88003049604e4821850e8273092c09c800302a20c0424980a1078a5a0419c83370eb21d3c5c9840f01223dbc65a85d10ab65c0c05c8c332272303a19bc3610e6617ea125c787066e11440878b928273000c0a881390496143c3c3842f2085092e38289368273000c0a880a1096a12c41e2841f0a1e1d643c38b930e16440ca1f810f1ff20cfc5ad896512fa25cc4b886810b9e337a001c027000604e418086f50aaa158c00e813d06f60e2c125835f1725000e05083010272158400180b90b7e092c1af845f06e22e4a1d4cdf7020237a21d1c49308ba117c254861d2eb10dc66698cc3195e0df460e424b8602158432940038602054409c80030496009c2b1801d0aaa04f484680c10dea12d4610850f06f60e2c1dc840f0e661d440d1889b031e25f44b1844d12f225a41f18f0c8553371c050424b8272009c00183010ac600742aa813d211a03040a8824b0d16143a125c0270ac600742aa813d211a1bd41af87b113f2092c2a489f0849725340a5896b0f0a028400e84b1004e04f44f786d902320fe4271865d11e201f482d893f01ea03b4297943f020230f2001c1390dea0c042b18151126a092c3c287b50f62000c4fe89ef13f225341fc88f12192416c20b89e128221ccc4c1840f23361c2c4f84003849604e40d3835f0602124c050845d08be2e4c337838b0c6656445b392dd095231fc001843d01d231b2125c1390b7e0c040a884b50962143c31085610a9217fca9a8c2082731174180845f09520c04050809900fa04e42df856302a2007401385610aaa15240a0824b0f6a114407481e28497092c4e689df13a2276c4cb894b15961e4436c942511f20cec418833328162762125c3cb004e00740a08357049623c447988fb10861f341b883a30dce046c4ae8959129a251c3c883a90bfa2554199824905510e8e50d895113de267c50786ff0826507c0a5884904fa0cec50a43718b7e0e8ca0f817106e2052c50743a392b2251c65482490bfa25521b8c6e70142507c856874913e23f941f989b48497009c00e81410b7e0284231845d07ea1b9c1d1941f02360fac403884306e208fc7f2941304950e8e4ae8959074625321faca170c364d921f5c3eb13f225344f883a90e910fae56583eb0e9225741d1895887d7289451083a38f224d9209cc3010ac617d42d881390e6615544b7896712d6250c37383f5074642b408d88450f9a0ce403e87490a9225c209cc5b102720c0400e8027027615548d683eb0d56143c3a8818f01820b747368f3703763a1a355c3010bea054434543eb8602009c00e813b0aaa46b42d88733027217d40a886ab0d76143c2b0861b08860faa35dc7512ede3aaa355c5b10d421d3c28743eb93f227344f0894d0db20ea41f590ad108653da345c561184116c63c385f502a217ec2d8914a8c37286c50b879113dd16c60a8828f0b620e6c5c945b188c6117c33083010b62152422e8301004612c4ab845b18bf617d418080a1003a009c04b809902760f2c2d885fd8de2118c22e8029003a192433492a48b63007409c802904e6187c02b965b26f504e62fa84b5004e569c0d187330bf604e416082df05ca054418080a1003a009c07a8097013219a409d8c210a1e16c43ac85e88b63259c4bc896126f625949b2907f16b904e625a95a7004e068c39980a100520074060868b0bfa04e489886f30de21d5c0a18275059217a419e937b00ad04e605084b5004e067c34585fd003a03040d184290c020c04249873d073a04e40768215012e186c09d96f30b6104e605084b5004e067c01481388bfb007406084b5004e067c05080290bf91a2e25a95a7004e068c39985fb0ca717d40a8914a8bfb04e407845fb8e0a1ba489845f5814200a43da946f05920cfc22845e58ac605022e8c9af13c226b44e543e587ea259c1f289ca87eb0fd41f089688aa75adc6e1444f8122314a0a8c3010142117422f84a9012e371c3c381510e0e1cbc207913117f6015c1258027003a30540a0875b077a4dec8d68eb50793071c74743bd9fca02821c1c4b509621db42fa430181760ef42f280bb0dd20c041de801d00461c7405182fe86030ef41d2850f060202ec04583c90abe113c2e885650aa617ec334838313ea1e8c55545fb814228dc15383452a11174605d808b0dd21bac55c444f8176))) (q (ReplayFast.packedGroup 6 0x4dc10e89f90f6a1ebc1a3838c826f04cc0458261005215344ac80031af21874a27898f08ba007401180a3134a01fc6b381f31a1503a6001845d08be353479d84991e7100a60018d79026603a4383875f04c203ac2b787870c3e1874300808b014212d422e8029004e117cb318f8b1f023e5c0bb817f02f612ec74c82ad1dc604dc0d2819f08563f94a1041378006117413080eb0ade117c045966302f63a640bb8d79026603a438381630f0e187430084b103ca10c410a821b229a04da074c26101d615bc17f817b02fe028404a82230006022c22e8029003a2d9c2fe82731d320cec1478f6700ae0dac074422384c2000c6bc87bb0116000c050845d08be0cec14782231f16068c19f869f215509863c381330116000c6bc80a1096a117400e8023004e117c38287170e3615942a587ab0f6244c4b31833b051e1cec051822303460a0c7898427101505560178151838a2142099c0eb000635e412e87870266055438b913102a21dbc28287be82a3118c22f80eb04ba1e1c0018d7902aa1c5c89883010cb2088c014846102a20cdc0d1415181d609743c38133000635e40aa871b02a21efc050833f08950546075825d0f0e04cc0018d7902aa1c5c898871b08be11740459663096a4c540508463005200742308023004e1eb4832876d061a4cd42b580a3289e0cf40d282b722e60b3455081e104c20a4c0a8430d8f0e03ac12e80031af2055438b91310eda118c23090650f5a117c09983010cb211740459663096a4c54050801d0046009c1cc82830a7e028c8318d2b102206943e78293800611743c181dd030a3d920aac45f08ba022cb3180031af203ac12e878702660284231802908c2008c2b485730f861ee4474815502fe02543ba8771073e1964a78829284bb1c2c2f94223800611747ce41a3935227144e4413380062e4c6bc40eb86ae04cc3c381a3000635e422e846122620c342cc8523022203ac2ab861d0ab228244a7822304ba3e5a111c3b5000635e43c2846308c21cbc3d79065141627b44f186d507ce1c4411188f312da210c2de9531139d097609980eb0ab2253c2ab8a09076a150450080031af2068c3c391310e3e1e14050801d004628341e885d5014626744c2953711e2432412e89c307a603443b280f308260cfc4f640eb834604cc3c391310006117450183a5182a1ccc50689e307560e0c7c485cf0ba603aa1c1c0031af21e142e6838319c215142a389111412253c47a83e2875704cc0d1878722620e9439989e3182a28340018d7914060c343c2860319c2244447a83ab070615142a38a09129e0f8e1da87148757000c22e8f96874b04cc50181a30f0e44c4186800308ba0e941d586031f2d0eae0d181330f0e44c41d2845d061a280c00186071f110e960018d7907061db4b17430d800635e422e830d0c3e3e42186c30d0006420a186c1331406000c6bc846308be145c3a88301061a157c2a28659129e28041c18a07074a28343d6822713d90e96001845d0b9e19f47cc430d8266282c0018d790f0a118c2308a090f861ee483e9065139e168c4f141338346000c6bc84b508ba009c22f83a50abe15642a3966302f6307c1bd87c30f721d7c18686b707060c0439b863d10c604cc0d28f8b1d323e5c77184df05590c360d1800308ba0e9422f9663183e05ec1bd830d226104ce347809302650e9622e845f2cc6068c00e802301460d5c22e8003191e44c40018d7908c611743a786710cd6098c324430180060c046bc437b800635e422e84610de6148c3a8913086af1bcc186c6f70cd50c063b5828e854f07cc89541a3800634ea074c00308ba117c4ec89d313be11fc33e8f82817712ecb75887d0909000e1f58633000603a41538785014212d4231845d003a009c22f81a31b62192405d86d30dee1be43e1830d0ac615246e384a902824c5430e807d120e2b2c18080bb092602847f283e5074a3dbc7ba80412b690c0600180e9054e1f0c05d84b5262a009c00e85630282124c01482c115e60dea112c4bf098239020d1c3570602124c00180e9054e089425a93150c660284231845d003a1184013845f0dda1f0c3dd85630a92371c254878700fa19c413481410756419454d82ed1fca068a1d5c027003a09a40a0823f000603a4153878501421b4c4838acb1fca0e9600180e9054e1e142d08333158e14021d1c06729ad0d5e05083011b8e15842b3800301d20a9c38d87170926089425a93150c66118c22e801d08c2009c3df867120ca4dcc53382ed0282078c0d1c027003a050407484b50346226c0c783a3089a4b746d24225800603a4153890d060103a6001866b01d213dc1808493014208940d395930006118c22e86f70ce202e40c38648844b03a41f183010aba000c11283a506ae1ee42318029003a118401383eb0dee0eac832813b0e1e4dcc16643eb800619aa1abc55b01d108960748003044a29042ad8300844b1c3405d86fd07c603a400180a1096a118c230802708be32cc28787b90e0e10942a1855d1446256c1da814b0e2a23f411285c70a2e1454a87906513ba27ac1ab83eb134e0fd41a280b90f0e112c6d1909d070e1db43b5866122ee28f4068827d138e10544294225800603a438680bb0aba256c1f18a2d11f20fe44ee950f044a25ea1fcc8e100061c3405d80e90a86288c2ae895b07c632cc2498a2d09ee) (q (ReplayFast.packedGroup 6 0x14973413387720994ac8411980060a2c148802a822f0d1c5b6410f8006462425b40eb8932406a050c2112625025e67e81cb1a4d022e0d590cc8053128ca3e4023a8863d6a00ec2c920ae4a9a001c023014200a419c8097000619c43358db104d2156c2b0801c800711740018c1f0231009ea218f40803b19c40458027003a050425a85c30779022e013801d028212d42e1800308ba04ca014c023000635e43c2845d08be00a4075810f01161c2408b85630cd61eeca6c85490ed612a48988ba100fa15543698907159604dc09c895913b6225c50b413981161c24075866b000635e401487bb08be008ca6c876b1742045c2b1878508ba1554254807d0a92043c89886d3120e2b2c38888f911c223c409b870301161c24075866b000635e401487bb08be008ca6c876b1742045c2b1878508ba1554254807d0a92043c89886d3120e2b2c3b8867520d609e47cb8f81191a1a942948437109104de011811701d600a40018d790f76152422e845f011619ac087870929b21dac89886d3095201f483582790d5a268451082192101045e075802900061f0c6bc408b8052022c01180a108ba117c4fb8117145212a404b822712ad045e0458a3b005227dc1d780eb147a1b540018d790f0a19ac37687bb0e2223cc45b811717421c7c39b939d0e8d045e0458a3b005227dc1d780031af21e140758a3d0daa008c2b189570a92287c38888f3211e276448485551429043e001845d183d03ae014808b01d6043c4fb811706be0d844ec83e113d1045e045810f022e28a40018d790eaa12d422e84b11726392c3859103147e287c2e78c8a822f022c0878a3b005227dc1d78917000635e43ac80230926117422f86010ac615543d38957183e285451f8b930e1632040bb81471912287c26286790296227caad93fe821f000c08b8d788053000c6bc8029021e045e3848936821f000c6bc80290f520284087833f03461e1c0bb8b92821f000c6bc8029021e24da014c117000635e433884250f5e1c1c09c84b508c6117422f8c8f005219643b5913106ae170c7c88185224e05fa014c0031af2045c20e8671084a1ebc09c808b08c6118451e89d9005210041f6912712ee27a4832835702fd045e01180a108ba117c17e833b083a04dc088808b000635e43c280a1147628f451f895713b21b543909425022e23cc4bb88b70e8e1d141ff85991fca26e209bc41d026e008c0018d790aaa1ee209bc00308ba007401381411d3104ce13081851d2d022e111808b026e008c0018d790f0a118c22e845f04e626ec4de81330c2e1b5437c89950952192413e83b32a7201f411f961084e7022c11184110cd5088e045835f000604666bc845d0231022e0458223051e192c0018d790142117425887550f0e2e4c725943f192e5a0413981a2851f008c00e80270aaa1792139c33f021d088e05082230116008c231845d003a009c3358273012e0a3c0a0427388ba117c25480228447022c01180a108ba0074013845f02660aa4254959b012e1b5c37b81408117000c22e8e990116028425a846308ba088c335867104e63f942e1828f8dee5152139c0230aaa000c6bc84b527320ef2111c08b18fa000c6bc87550eb21d3c09b80a103c602e44d589b30236088c4a4408b8116008c00e80270286157409d4261a35a0f0a111c0230142025c001845d183e44c41ce838b0301022e01180031af211746478c931d322e4c111856301163e442ae8184844709cc22e8003191e35e46498b9308be008c3c280a108c6371c254807d2bd23e44130827d07661c5447c8831044509ce4ed83c512b109864cb8947022e2582111c2a51ece0dac0e689668433268419989f082ff028425a85c306e23f920bbc00308ba12c4a1f8c96828f000c22e8c868267000c6bc845d026619ca09bc2d1000635e422e86710267323c08ccc93172503ae0018d7908ba31bc6388b9281d30b5c7b3408b896a171c1bd85c48053000c7734023800635e4099861d08ba3e5c0018d790266187c22e8f910116000c6bc81330c3a187c014852501d6153409b811911f2220c258944f004603a4070814702ee127422e83a31c8d05de001845d08be33ac24c8f7f2e9a390a0a3c00308ba3e1c7c4849f2e9a3912074c08b08be1174074807d2cc503a6075808b026600a42a68137023223e4441800301d2127208cc0031af21e1423c8715076a2542074c08b000635e409980290a9a118422f861d0a7e05dc050833d289e187c22e8119128a092c4a682191286051c0bf80b903a2252419880e901c63c8a0bfc0a1067a12d4aeb817f058225220bfc00308ba0cc47a04147928a08644a180a1028e0cc47f28948828f000c050845d01d23cfc0f98a4501c6078a08cc0eb000635e4099802908c2117c30e853f028e04dc0bb80a1067a513c3c283b50e2a23ec3e681710232261c10e824b13dd046608880031af204cc014861d02ee0284a27861f0232046c111895f02fe2602111c133000635e430f846108be1874014853f02ee028419e824b043a25ac4e6817faa3e3f94337417788be04cc04580290a9a117400e802306dd04de230845f000635e4099861d01160984014853f289e153422e801d0046263c09b836f12b2028419e821d049627e209bc13304c200a42a68959000635e430e944f131e118422f853f072a028401184b101c2) (ReplayFast.packedGroup 6 0x467c28c85091d7a4d3c01e82e515ce39a403381b51e020f747bb837f05960b3421e82d306d62eac11d8c30814f015c0538cfd1ba6155c6fd40a780ae12ec22c84850c2215746aa8f5f18ce31ac7a0849916c200cc446888b23e2446c43c816302d256049fa8e8b0c9a5c7428d80a724de071c768857d0a0257ec2d486650dbe138c975455d80ae587c2abcb61274603aa2a6c69f1f3914a6169836b0e8210221dec4bb092a14a433a854d00ae01042ab8dd31bf65ca43089363111a222c437888508da11ac1de8d9d00d2157423c8e008abb446c6d68dfb0c22307404895bf0d42381c30e91150ee22fe46dc8dbd264a15f438d97010b51155e02b80410cea12542ae97290c224d8c446888b223621bc236846b0c6613dc335873d0abe155c033950d077a4a8426a8f5a8abf038c21791a50aea4f022aec4951eae2b9c72e80672a1a3f440a286a11fad155e39e81b3082a0eec7098e0b038e55a20d9c1b30b5215d42be840f09aa55a471041b3838e06ca04fc04301c6027a2a6c529092a11942a680f51ba6015c67e82b909520a7453c454d88ca153402b84a90aae5ca49b18d271d16591c447455780ae0ae424a84591b0e5c6c7ab8eb500c240744cd8a790fa61a8408980f310f23f5caa884d92b023f4432593708aab071c0d78d2c8a9b012c2a5cb6b0a8b03cc92d43bba4de45ac1dd952c8a5314a402080568a5314a402b8485092a4d8c446886f08da11ac2a2854b1ba614a4242849526c62234437846d08d61a7c2a2454b892a4d8c446886f08da18d4235888b10f2401cb9484bb08b2152c34f8c2b18522b9c70480ab00ce5434a70900b217a5b8ca33454b892a4d8c446886f08d613dc23686350c6618440bd926f0d3e3cdc0e3854d15ce152a2a6c49526c62234437846b111621e480384bb08b202acb4180672a1a538480590bd28ce098462096e28a97446c70d857d0b520b949c145459c0a5ca475e8f5f09ee05ec9379363111a0ef45738633223618447208e25038e152a1ded363111621e4803849500ce54345a9900b217a0ef4a3345338d3e3d5a294c533006a01042944533892a12143089363111a222c447886f10f21f5c236846b0c6613ec29985451aaa13dc9b18893103a223488d86110d3e33fcb3c8d61038e10f4117816324de34e42a5c57d2269151624a9363111a21bc23584f708da223c3eb888b10f21844b9484bb08b247c4ac0901d02c6151433b85011ba63a2c9378ed08a8b4d8c44787d7203a12dc6ea45338a1e14a669e869f1a91143e24a806123e25604042816f0c4a09f4939869f0c75141639f85a88a0302b49ca44af909e12ba279c46d096f18cc25ac2e50cdd12c66c4869f1aa5127e3e387c4890b3d5c34f8fd488c7129c024846288ff135420b44798aee568a234c4d501664a843ef44638a3605ec87180a51e6a09940a0446183ca0bbc8e8445f8836165a084d41d00ad000e001810888bb000cab7415b8006056a226c00312290a26001828882bf000c0af428180060a0209ac00302690a160018284885f000cb90442d80065892215c00318f505ce00181728847000caee441f800649f220ec003225d106e00193e4882f000c89d44158006407a209c003258110460018ff2881f000c25b402b800600aa205c00300d21364b90831b22fa480c167862f0d290e4625d867105a231cc1c84401816a0ffe94987de87f3000c034823705c64714af8817287eb533cb2043eb80064e4a1f2c49516550f8ea01846887075b941c143d391ae49821e8c69b0ce20f163ac8f6087874a4c44543bda93e0bc446790b0876b129ca9343b3807a06d21d7c4fd223621bc2d5938522150eae445900729dd0a4e176864705250e969948126874713f42d343958926549a18ccb4f0fd90c5600191c5046e57c418a8319122a2c4211ac003238a45c411b95f1084e45e419086bd073208d40968288871b10b485b83208707560c339437bae3e0b321b8d1fd23990dbe00197210b0e16249a791b282a7000ca6984d9221e01a402192590d9a40fc9c982110712054c8f2419380064964b90819323490d862bb86030b510d7e001804d238a45c411b8b6901aa033c25b802b0e7213cca64435da47a2bca139c00304e6407c7fb435b8e125a2a1abd1af0c5e18b219dc87b219e21fa089c033111a222c447886f0fae11b423580850482044a19cc1d7267d0cde31f86710e9e4d3c9158c3f2c5604340ee4331815612ec22c888d1116223c437900710f21f5c8059581246e1a1c425430d8006018424c888b111e4a8418687d709661354aa2872f010a0a541a587a908150c36030900710f2515cb1c958086031dc429e42ff8b0a14cc26a910285fb161c28694a88587497402b429985322bba154c2ed26090a961728293a92613dcac68673034e39da148c46d184a21b2050c0030cde19c418884d9235e5c845cf93e520d64d3c1cc83870726164c050428fa74655b2145c57302fe15c2143c4550c5909e60768a4e84e713548e9426980060414029802a84c30d6c1ae87c484470a1c83542198ffa57fa109c7590ce20b445758390834707e426581b925c9067e37d907c830b2e145c58467170d05fe37b916e82ef15f4475414783ae4f0c2c5813980060414025819f105a0854161815a8253084c7a2849b1a9d04960948005024904de03384c7260e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x471c68a46a7892a0b94048842d0cba13dc23588710ce2223c2e096eb0262185468c465d8c32174c21682e52afe52743a996e5004a08f461f86d10c7b0e741cb820d2c9917f617293c30cba17f48e3863d238e01048f881691c29197603085990b9a10b42d196eb0c2a386432e866e8d1f36348d58f968d1735548d58f408d0f1d6433bc2eb0ce1198612c83408cbb18ccb1b465385d6194c32cc1010d3639aa329ce692786039441780bf1d363e640ea914f1dc918f630a860b1ccd186e6c991ab1f39185e7af85ff8d423f7a2fec5990bfa17fc30a869f1ec117feb75888f0fae03ac73945fd8bee17ee30a860b1fb917de0198061093212ec8f880bb2dd605a4446888b111e168c43788790fae56d4a5b93f5010a18dcb0b45f59a2a17968d58e468ba71d6cb14455d80c2126425d80352dd602ec8f8888d111605a44378879296e11b424186e311311416bb881a489cf01a456f413982725632240c4db081d0cde380870309010cc627b95fa863305a4b684227892a018401a91f12b02021482e846c83674e2c10f86dc813f027c11381b3267a015c18c8de30092024c99e8d9d00ce184425d8091094e484423a8dad0bd213dca438dbd06621fb488d92490b590cc660e937720160794177951a8633024c6ce8067182e306c30884bb08ca1254b949363066e0104b4297592a1a5a0c6d6888d111618d40f281ed1b7a446c43788790b2211ac241904d2026376c0d3857b0a090c3600c938c8367089c308809f0366015c67e8033093201845b091f11116058c0b488791b5a5604325830d1bc648bc18c8e05235e3674a8692a109aa380218cc51b093212ec5b0888b10f24fd42928061183a04046ce93a7275a54340f28dbd1c02565408282df246a43ba186c03300c212645b0888f0fae021414b888b10f2560432590070c2247c40b3816f182e306c25d8337061a381485891af11a63674a608852861b305c60d810106623672152c4f7092615720d9c2eb0c22024415282470cde18cc02b8337036635a45fa8d152b1a2e7c0d38d8d0aee0c64b6041b385d619bc3198057066e19c4378873d0122091c5b081b300660c34446958d0c7e446c0d385672ad2398a19bc49526c6010482041b385d619c439e82470c2212640308b61111a223c88d87d725b60cdc019830d1c1a2d8c0d942a585d6184425d809100ae174c2f285f51b2635a45fa8d152b1a019c0d382a5092640ec1aa91ed0c7e13dc693922b290e34dc1ee82cb05de402c33884e70fd90a9603382eb2b1a2fd430884bb274a5a0c446888b1a6e446c8038879201652341778525054a4a14165863f004a0f7491592348beb0bac2f286110976116424c806116c200cc8f8888d1116223c0b4816f02ce446c80388790fae56049fa80850e020a5c2f9958d034e17d405594c12a1a098498445f5834e0bac70a8b631c4615f45a745f39c8e3a649d68b631dc51796080882f1f39174e24a93630082223443785cf8b9e11b22e8cd272d062d8c69b45cf8c66294219bce291cf25a0c5b18ec0844f027c113933d1bf5089e04f8dfb0646024417582270cea19bc3198247066e015c7c88ccd19a2334c6c38e5d006656345cf8499034e3f447b8860b27ba55acb6881f3053e0a5c3f88167223a08b422084350b63207c352456789aa106c2b34337892a361c72e85b127161b7410f96ea848f0bac072929c844f0bac0488227048e3e447ea8cd31b0e3974ac6849900c21a6c7eb9299066e16f6a868fd08b63361c0308e5d1116223c80387d719ba4b6c77d8b631d69091e080882f1f25089e1758465092a471c72e80571faa361c25480672a1a01042d196eb2b8e309430087d310da50eca2d94b708da091c0b1822709ee18cc5da85730f6619b22d1c03500c2125425d888d1116223c43788790fae52dc23693f528b64b6c31b96ac8aaf30943e9454b83ca58321dec4f724dd029e21e918c813f0ef40538057013e374c6fd8de30aae184467e84a72422467c32185e91b5a374c02b8ddb03c60dfc21e836b1646294c58e80f108a21ebc461409f813e152a2b8cf911d32391cb958ee2813f010c02b84bb012215c425394bb2422467c27b85190a1218cc31f837f013e168c2d883c90b7a3d6c7168e368b7b0f2425d80910b7a173c62e92271c7e385445988af05a600f41b588290ffa5bea2e7ce631d72336c03394870da23bf42e3c5950ed617163a793568b7b0f2430884510c4217142de43c983820f222e2cc5d244e38fc7358e15116610f443085288b7b3dd475c843d06d62f3a2d8d527082a309c61d972b1899168e02180e300d250349f6409f8086334c7ab8f711d6a027ca9381bf1cba3f4430583248ae33d047c88f670c2210f40e386a11f3e15c472383251f2e10545fc8ee305de03122b8c0c30abd152e02b8571009e152a2d0cd5f0e8236522b8cf411f22155c6b445698c3a297a2b3c4d5287e4094207456585ca2d3a2aec73d04ad06d60b491f0814f0ef405381b50ab33814242c69f1ba506d602b84bb08b2024424286110aba31b47a084a7297648448cf84f70a321424745863f29b24d3c0e0803d0ab238dc033934d1eb60b940da8ed107ba0b2c1668025047659fc10383208ab352ec25380e300d240bc2ac85471569157634f855c8abf2b9c723455d80ae12ec22c80911f3a339425394bb2422) (ReplayFast.packedGroup 6 0x1914320856687571644b55436f89760eac9d242ff818640fc17f8f91231e4b8c58a42ff80ce1254a868fd1082a051477d8fd703d21854b4242358976024411a82572222024411a804d0cea08fc6138e4705da5ca41138e15062a12ba113d363111e1f5c4458879111a21bc24a861100c2089c01a94b72b0211b404284fb2c4108d672e82a905da5d0c11f842f05da361c6698f910aba18543058fd712623f420d9c3db0da105360a6809f097606cc11a8dfb1b3a463c24983c3274908d604f814d036608fc0c38dfb1c0a378c308869f1ba60a448df8cfc83670aa40d982ff0122447c1b784af267a08d4299c69f1e8108d699e911f092a5ca411a869f2d063a2c0e88ed0846b4cf488f82ed009a38540e88234895f35a468a96632e5217421b7cf9d1cd21254b9496831d7a074478042ff83663f546c3933d0a6506ce11f807d093201840d9861116c20a4444787d72e4617ca0d9c23f1cba3e441768291245a06ca0a6c09f029a0bfc257865d095e0dbc04f814d05fe168a287c187245d12be1b7809f029a0bfc04884af183a33f46f197290a1d12be04f814d05fe0dbc308823f0976116403e849916c22234445886f10f24fd43818e05020203d42af85770a4e305c6f184a90c2e52dc49786e3095d157e1488de086df027c0a68dfb05ff157c25d82570abe024417f8bcd06dd0bfe308823f0122126481f82ff16d218cc30b8c9306bd185e01a95b485ff0a447cb414d813e053417f86170cbb4dfc67e461785fe027c0a68dfb0b4701845b0888f0fae5c8c4768dac85ff027c0a68dfb05fe378c04f814d1bf60244b948c1d19fa143e1fc8dac85ff184411f82911bc50a4e0498d88829b143c26b84bb01220a4c17f814d04af447c8c7923f0c8e069c24984f70b46095a17fcbcd1ad10a4e26b82ff029a2d84446911b0c220a4a0a6c04d19a60bb491f8647029a142428c823924ae103a17fcc9305fd17f67c9869f1e79168e39e935e8a1f157c308850e8abf3f5408085328a1f2f3411f809105220dbe5fa82ff86be40fa148d6eb111e1f5c4458879111a21bc24a80350aba52dc23684fb0a1d07b60f2875f0bbd03ae1f58e00813f027c075829103da024402b82ff183a378c6ce8513079e126401983eb1c02182c0f996c12da21fc40b18169223a36b402996f91bb64bdc70384412afa08b217fcc1d1bc60fac1e7842f1c02161c2c4858b269e36f487f914f1b5907b6048805703da180430a860b1c0e0bfc70041ed8082305c60d84950cea166425d84592dd607b4446888b1b3a203c4378885085e0fac236846b0aea162c70086370c6a36f40f5935d2c3257bc39385dc8523027c07582911c0a0dbc6f183cf0932144c9558e01294259aa148c36f01d6027c02b8e052dde0a421b7c0eb06de36721e7cde3235633f21b7c0eb1c0a04042ac427f8126374a075c09f01d609fa0a9c58b081d03ae075969f02a60fac02b836f0d1e5b043f687f1101e447463c83cf267a5d14693935d1a6d0f3e34583cf2356155e3508d94879f07cc30583cf0abe010c2ab8d6c8abf029cb98822c8aaf3554afa81bf1ab10f3e0f98d1f1d023a7402197312be90dbe1f58091093200cc1b796d102d23a64aa0954e86df3e5c75c8cdb009e144c23d863f1216190c8b38efd03aa0f3a1aec1bf2be9054e03384952a1a19d41f5805703da185463c8fda81d703ac1ae8153048e185a0a9c0910bea054c5fa836f1ad10d76b4f835d07d6091c70a97451cc6453c711435d80ae03acb4f807d01220fac1ae80f31c8e398c70a904b229e0754711435d8bfa1f4c43c95810c960fac25d84d9085e0d742c5860b287e1a441b7875f1dc60ab474c435d99b60dbc7cb40eb80ae1254b4f80eb0aae0fac99e835c8aaf125402b804107d60d740a98e631c6e385471f955105a610f41b581bf111a203c42e886f26ba10242358e230e7a13dcaf9415381c6054a1aecd271a2a363421795510b16223469b880f26b903ae33a85990bee185430580eb07d6091c3438e6681d7166433a85f70c1618543008061092a0fac1ae87d525b603ac744435d8082022443794b708da13dc319949d249e3dd475d8c131dfd09fe04f855f06ba09fc30d8557267a1a1c69f45578c361a7c345427f80ae09fc99e86870aae12dc148c041092a0a422abc1ed0c2a365a13fc27f07a31a7c17283d084ff1254033950d08ca0b946c98fd90cde010c2e99583289a0074a7e82c5242d07b624a80672a1a0104b4296eb017607b4446888b10de401c43c846b08da402ca33863504fe231c467865086bb157c06184bb0122126402b80330b460d7417593c30d4e155c0278513031a563490692150cba18fc26d9713081e4ed48b381691875155e17593c30932019c74c855725b51a9e7ce82eb2786063475e890b1e010d7624c807d018603cc1ae8ae529da3d021aec0671ebe4db43e9900720160bbc1ae45a38932019c2cc950d0b465bac25b81b2814f029c7b084411e6d185e99e8d148abf015c63c855e8bfb018424c80eb25b63a2a2afc5fd0c2e1a9c8d5855e8d4f186c35586538d3e355230bc5fd0122126403086a70ca6185c34f8e728d4f0b949e1842d0cba385427b85131c764b6c0b4836b037e1f5404481248bfb0b9495180410bfa1a9c35686150c16399c5738d908d5b010424a96eb09e7223443784f28d57)) (q (ReplayFast.packedGroup 6 0x49204bc50f023e025c6e945f388b217ca04bc057023e025c1be8f57092a12ec1c887591e6e3d8416c96dc823f11f408f809e8bf30b4c6ed411f823e015a14cd4590fc61f5c3ef8879092a51043e586e3053209da08fc5f9023e025c59792cf0fc222349b18d868bf3015c08f84bb012e125459786a10426365208fc69f012e047c02b84bb092a4b3c16a87e121aa4edc44686a10c2255447ea8e5d1fae58147e843db83ca17e208fc0570d3e12ec04b849508fa0b549db86a104263f7c2058e6a812f143c08f8dd3023e025c7af811f0c720f6c6aa8c231ead0f6e02b80390c52012431c811f18d2129c6368f572772071430887e50d3611d48158f61233e13dc28492272bf616b49a78f5b1da21cf43b6861d222655d43dc87bf07b61c6c22546398c52144c31c811f1eb65284739463980ae00e4b01860b0c7218a408f85131aaa3b443b191f11d16058c02992f68c7346ac314c11f1e8117ce42588792e91047e34f8097023e3e722d2c74f0f75047e34f811f00ae2cbc04b85a50c363f522d2cb2f1b264b3c3ef90050d423f7c0248ce319ca129c9088475233e3af427b8509269e2a9c3a78fd926f21db439d83cd18720f74780411f812e143cb0d41098fc24ee204bc109097611f432e809700ae3d0472392cf0fbe221408f8f910b4a171e1f58f968b4b136430586a11f3e493c217853d0aea162c3af889d1dc5047e04b8f410212391c3508f9f023e58147cb411f8cba025c7a08057259e12ec0848e47165e1f7c3088885023e35a20f6c8c303da45f2293c8852b45025e32e81090976015c01c80972356149c6348c6d1c6e35541f5842f1eb6162c2c485871da24d3c87f8ab31d15149e8d58513007212ec59782d50bea2fd45f983eb085e1a3c2c48587269e11cc24990d30c12140e9278d94812f025c6348f5718da38dc26c85030092129c84492112a4e3b447458f5b03d605da281c4bb1aaa12649de409780ae143c96787df0fca40148158091012e012425383b509b211d48f6929f09ee17a42ba958f19a63ad4a93908908c33f449ae8efa86670a5419994e301450ed672e847523da18440e284f71c2a169c55385752cfa398a04bc09100ae2cbc25d8d151b0e0ed42498096876b015c96787e1111a0b5401c90d32ada183c6c696051b29025e26c929f0aea2cbc5fa92cf0fca40ac28791ed012e349c1da8d8d173e11cc27b9132876b136494f8575259e1f7c44284bb0c062a9c27b8475002e568a08fc06908f1042602b81090cba0ed408f8f40876b197402b810900ce46ac08f8d55093254342f9411f965e4b3c3ef9007022b0facb60868e8213042408a811f1f223d5c02b92cf0fbe401c9bb81e50976019c80c82ef05aa01246678cd3094e47b4a8d952721b9047e08a8109023e3d042308f5b009231b463483b488c3012425391ed08ea240c74542f3839e449208fc115021212ec08f8057259e1a843ef84611f3e3e5c30e82f288c312ec02b92cf0fbe1a8416a809106df0124803937703ca019c80c82ef00ae00e40558459094e0dbc5fc8ce72a4d0dbe2538cdb23da546c75c82331df90bce3b88460846715f45d480f9079a5bd208fc11500ae4b3c3ef90072d8104761e68231059d04562878dd30a1e37ec084850f0122378c08a8e01009230741da41158a1e378c0248c1d012219d408a849323da467c23a8dad0c7e48ac6e28dbd0b8e0db208ac6030aee019c05584bb08b213841b7888d1116446c411900710f240649bb90bd28ce0bc417981fb0da61c0431485270d521abc39186510b4a16a446588d3211e221c42985030c72047408f81150f8a08cc14d8327000d1186033900710f24064230937682131c846aa87211b0e1c54390850f018603bc03384bb08fa0424249966300ae0ae496791ed0fbe025c803901906561c9e0f18a4c828b1d3c9154109821255b4350814500720b54234c4691b1905160a28d448213042444647158e2a1c8632e8c231eae2cbc02b471f839e3cda38ed22b08e51c562878cfc8dcf47bc99f465d88fa027a287c6e70a1e1972388c1d525ad143eafe850e8e1f08dc8e29171032a0f5c386c02b0dff01b419046f38926463a377d33d1a511bb617790c08abf18bc2af46e788fa02bc353809e829b11f40a646e186f6103a36dc3cd2e711b661e682ca836b00c430881b48daf077496a46d586fe146437c9492828b05146a546d3a00e21e480590bd05e218a432888cd10991aee195943a8d5b010c07191088d5739740498d868d4f0bb4346c237162d1a2e2548a7887a7019c1e9468784622bd232ec47d015e027a2f9c3eb1eb517461f58d8c8b471a846cb457185ca48f490542e185c208dc896837b01aa103a2afc3092e723fdc349455d80961512180c4d50601143e23e80af029912be0a2847f0eb90f0e24a84991ac90dbea00956c846b11440538aa2844f135cb7e414d813e089c9bf836f013e053411a8de326c6222c803927725223672113c36f013e053411a8675047e33f40308b61111e1f5cb918dad044e143c6f1436f813e053411a8dfa85ff0bbc35f42918d1a1eea12bc15f02c108d625d823505fe095c11a82ff0c22030c25d8091223e069c148933d06de125485583c30ae210547cb83251ecd0f0e64982ed009a0c52148d03f0c22019c061823f0122598c25780f32a1a0a44935944b1f2e) (q (ReplayFast.packedGroup 6 0x57c41cf86411dc63e5c103967f2c5606ca047c09707ca023c1348559012e09a417482af07ca02440238c93046e47148df8305060644a4af891a7073e040c142426984d2025c1f292e10a3109a61f2809707fe023e8c7823705c62bf4641808f04d10ffe1ff814d0a061a7c1be43ff86fa14cc0a693f10d3e1f847ab888d26c50f9604b851f07ca121c0a681bd07fd0f9604b851f093e0f9492e8e988ab32cac0a6451f812e4dfc24f851986fa14cc1e2c14d092a0e4434f869b0789127e24f85eb0299127e04b849f090e0ffe04b814d0a1e117428c803707fe02c228cce99166a117224fc09726fe0df4299814d092a1a7c74591391ead0df61be809726fe127c7ce83e587ca0532272c1c5037a3ada22ec0931dae1254723437d86fa4dfc04b4273838a09ca1bec45d06fa02447ce809724ee391c0338c93029a0fac7cb95150a3111761be845d029a2cd424a8091012e0e443ac93b70a0e1a846368f5f1e6e072418a8e8a88bb0df424a814d07221d642728e371ebe3cdc7b084d9085e114422e85b9014e070ca7544e5892a05341c887590bfe12540a683910eb2025c287851f09ca0854abe93f10d421f8444683eb2aa23f6a10ac4150429147e24a814d097606f486886a10c160fac7ed44e5892a053425d8e8f1d7e0b5cb6e437d89ca0df404880971f3a3e446498519029a025c1ff93f88a330c5474c44e586fa053459a84e50a071c7c7ab44e5829a4edc59a8b4105ae0c9c805900711165bac2cf8f7089070b5c527437d829a120c7ea837d1f39120e04b848324ee391a17fd4cd087a079417f83348907053404b837d24ee397220cc187237d05360a6850f012e061c94c414d890605342cc80970a1e1394061818724d6493c07880a708a20fac33584190c1607cc55296850b76374c91f86a11bcd10666e886a10831139604b850f24ee367210ac0510b16074cac4842f105a085411b815a885710ac13a449faa86025a1b6d24f06d90c5602382e30629121e32391be8907143c2ac411982324a0220cce0307d637fa1dac2d304990dbe67f80931b3d0bde18482df25320b2433892a30de218bc11e82f686d356ac1628ce88677187c8af42f786125ce42b3973c85270a4c72f427383863dca04fcec91d02353464e8f3c812f11f404b809e84874d3c91740a1892a12ec3ef87e310f21f5c43894b304ee516ca0392df04fa0ec431286e30c75025e02b809701421254b79803b015212ec22c837d020209cc030933106764c9c2fb876309061f84437860b280e4b7c90f86370486127c3e94273812e028424a8b2b04e6025c05084952de604041be8b2b0fc61f84438888d25be5bacaa886330c2a140c6c28d892b6e362a139d2cb1abd02860508056822b00bc0308499015212ec3ef87e30fc221e43eb888d29664fd404190f92aa213840a5816f04fa18541509375105617cc82d84e50a59028604b84bb007204541b482f705a20b64050806725ce3dc40e293b925ca1f7c0f9900720160bbc13981e506dd02863c3847d0142308c3548d1517ea040428c40a18f0e11f46698e5d020202847ea42f7822a025c1b483b5189e147c32e803901661f7c803937703ca402c17792e705ee0dbe3c38c7f2a363b6217bc049007202cc3f0888d09764e9424981c50fbe401cb6087e520561e1c23a84f721e2071401c80b30fbe401c9bb81e52016106417780a908b2019c13094e125ce1f9c430836f05ee3394a8d8f0085ef019c43c867f05ee1c0c243451f807202cc3ef9007022a025c1b483b526ee079480582ef25ce030c3c3850f08fa334ca94951b1df50ed601c80970a3e308c1da86a91abd14660508d92876b025c01c851f0da602cc3f0888d09764e942498c230c2207143f2902b0a1e0ed468a8d8d020247b46c9842f1a4e56dc2ba85a11e610ed604980492e2e0ed473185190a3618a41bf8e1503c61874b2c46d3807202cc0e287e520564924ab4451f81661f8444687df10f212ec3558e5d093252cc08090d32aa2192c7ea86151fa20c4434987711fad09ce04b87df0fc2401c80582ef05a2357c7ba84990596147c1398f768d53024c71f465d9abe00e405987df200e402c17787e10fca40ac32e8d8d0d5236542d0860f0d3657446c986af882a34da354cbf91b26147c2499299250a47b431982311cea349a32ec1cf00724924489465985b23dc21b4cf911ece0b6401c93b90fbe401c6118d690126391c80596c10976019c0e292e503e2538497387e710c202a41778f971922323423e928505ee18bc5718f9c85ef21e4033845905ee19ec33f884b090e15ec2bc852d114222a442b885307aa10ec1b484028beb08bc0b19434822b025c2fa8c4f0cb200e497391ab0a2634dc2c593991b2a45ec05987df0d36401c08a861a8cb300e49738ee3189e35a40338c9d1d3254547cb84151f3a1a6c5998f9e8beb025c32e809108fa17d432c82d105b238fc0808f7709b250fc050465980c21264289809100720c8c25d80b32512434c3ef87e3052e180430a860b10f21f5ca5993f50106058c0b3945326ea5be432c45f5a356024425d85f517ea040430d84d906220fac21786970d1e162c2c485870ebe182c69b934f055a43fc693465d9c8e024c0808d691f3a10bc1f5858b1f2e03f477146398d363f62314ce6b0d3639a21ecc2df07b20b2a08fc36b0392) (ReplayFast.packedGroup 6 0x395a050c08f01423f0a08cc64724bd028608c80a100ce131c0618323011e11640a4804f1ede053c02b82e525aa496c0b68ef5076609a4757416d834e10541038fc682930464050806701560c8c04780bb0532015c16a92cf0fbe1f8c3f290070fae40ac805937705e20524757921123da35fc249936c8293079417780570072023c65f8cc3198232f433a8459039608cc77a84152a363f1c6bf80e9049e05b40a488db1ede44943514299a31e23b49bf84932cd23aba134d21101e5053e08c82a90142023c13480ba823302840338675011e046405d8fc31f1600ec14c805705aa4b3c93492c90fce1f7c3f18d7f05de0bc4430900710f21ff44389377029e124c7b782a1061a3aba150cd7f05aa13f408f816305410c360bd82a1839e030c19180f12d2e4adc1678fc7079a2fe4a6a8fcc829f019c96f940728ce42f485884f9029e234445392b70a590a66047803b238a0bbc13e92c884d33dbc16b81cf08010466050808f08fa046402b8f6f05a609a4b31804305ca12d496a8671034e1cf4378944d003a10f41e682ef080a402c803885a84d3023c7c5804105ca12d433886330de211b4376801c82330284033808f223e0bb40d3866f0ce21914320873d1f8632fc2b38fc7269655a2050c0a10646023c23e8119092609a48f6918f1f86395c757805705324fe46bf80e90fc601843eb8169049d09a608c80a1011e11f4b318fc31cae3e2c034803b24ee015c96787df0fc61f9480287fd223a40ac1348fcd05423abc022831b061909a60e284430c2609a2150c4fd185a57ac77a91151f8d0466050808f08fa395c08c82991afe0184150928b00ad0a6602484a7227e11d42848324823302840478e571f160a6404780a11f863e2c89c8eaf1cae136423e8069008a230c18d960d0d2a10c43178119059e0414480432589b210bcb82943f0a7a1cd49bc93530b2d0c3647284d90d2a2fe4070962d02310a8604792771cad0a666bf9269050b49dc02b427d85ae3dba134c54b045908e6ac181b2840f181c19241b38d96165c35c8648829b041401541158092191c57e82e3046e45c41eb842a814304540504145a6a6103a074c0e91afd04565b580ba81d3510c7a840c9a886374a05dc08f1be902d6a62834c8143023c72b4097a6c23aba047c08f016a028404b92e324ba3d5a047c14d011e024405a84990142025c25d80bb05ae44143ef86a110f252cc3258647247e497411c8cd31fae051433540bba4ba3dc205ac14d1846023e04b80a10de6023c05092e3012d023e07480b5011e194c0478d92816b02d405088ed012d02d604b814d011e028405d80b50192361cab68115006e11a205ac08f0142053404b888d0fc202d208ac08f1a4d0326050809725c60324074c09724ba0282064c08f1b0e023c6aa8097014248fc27b8647029a03243f2902b011e1a7c4768d272a8e364c68a842f256219aa064c097029a023c05a80a08177191c02a82d1046e23b492340b59fc202ec05a925d2d1102ee4768d1b05ae3472050c0bb01d202840a6802f00c212640548097047e12ec22c87df0fc61f84803887904c21f5c805833721f20cac06440a1814206cc0a680bb012e441416892a3022a081caa18f9f0d363e72103c1b31e81045635082d71ef103a60a680bb093203a43f0888d0366028404b823f022a554434f85c71f3903a605d814d228603a40d9814d012e070c8d88e3a81d302ec0a6914301d2070c79b40e98176053488280e9036702ec0a69327017612640a6886f25be18cc3f0820728b102ee142814d0176030c24a96f3014212540a683910eb202ec04793b70a0e1a846aa40bb892a053404b80bb23625bca05dc0a1011e02ec0d983c51aad06ce24a814d07221d64047869f0b4502ee050808f012e02ec93b8d06817712540a683910eb2023c2ab40a1814202ec0d98f910932030c0a696f3029a0dd49db820785a219ba0d9c14d184602ee05080c3011e053405d8d6507865bcc0a6803b011e025c6a991c505de4b2416b8d5c81770284142814d166a02ec803900b05de471404b40bb892a0534436888b280e167cb7540a183663e440a68207036602841918269039e38ec05d80a084d305340178061093202a404b823f0976450c3ef87e30fc221e43eb888d27ea52cc87c80832ada09f41d8814b054220ac464905b0a5a1ac42bc85f30ca1081e14281b3814212540a696f3017746c404b40a181423e440a68c23050a028610381b3029a025c11f801501760dd4134866f05a202848824269829a025c11f82990d3e0b5c7b992771c7902ee24a814d0976073c18680bb1e6e0cbc2cf82772382501a103c1b3029a023cb4441b3829a4fc40478097047e06cc1038d1124ee12c20d9c08f0366355434f81b3011e025c68a92771b25081e103826886eb018424a814d0c664b7c43b87e90fba44141ba90f8817701840a6849501761c04910430da882167c86a4285811e35a2134c2990141081e0a693f10fc61f5c24a8097047e018487c832f014106ce25d8495029a4fc43ef8879066e1f8444687e310e21f5c96e95930152018489e8b18826f494c7f041038b3217aa047c37d012e0f94134810325c2023c24a90e92309040e04b808f0926463c24a826905d20abc1f2837d01220534287845908ba3e44649817b20c60c34010806d00d645a4a118137054e)))) (q (q (ReplayFast.packedGroup 6 0x12be1ad80a11c9a3d2402b8deb1eda4b3c21e81c3095e1a843f282ef1f7a44745fc8fb503e6182c11644b1887a578a1adc09106120b7cb9c835b250a18bc11e90330d261354338866f0e6e41a43aa864906fa4d3a257d2cf0d421f7c7de9007288a07940f481f31dd6532c7da40c5887a18440628eeb082a3ed40f994cd25f25112234c043195e130404884a7297647b48d5952709ee3a947d784691f69127e1c3844a893318ccb65427d89fa09f49694487a49e3ef2237c0390692095427b917488d3070462e4431a21622c41d1442b87d63f1a205c6a11cd510063508f5a87ff0bbc36c43e587663c2c16b8f1087a70b7cb9c906923a50d3e18482df069d02ee1b581c901750ece16c83b2878b41ac34943c3954e3a921d9c2d51e6d0e460508dea86fb0124253914686eb493c951863305a224e21aec4d51262103a159c2b302664acc23d410ba34e042c015434d86fe1bec32190e284330dac2618e7504321f8a19bc281056d0c662c5842e861b13f41b580bb9696049a050c0bb0f0e11f417b80a085e33f0418c8eaa84fb4e142d642698c1a577a10ad2ef1f8d064e01c80371cf905261e99011000a490205dc0bb029202840a7c04d05da53f4346414984fa02840c9808f1be6052405d82151b6e160c0f58c0f1b9a458c86d818b102640143f8881719ba57d46cd830d1bf105260c9808f1be6373405d847d014236a40a48db70b1610bc6cd806725de07cc3f687f110de447413486330c8e377c01f8ba708de13dc9cc814e84d3493c0a7cdf906ba3dba0a4c08f032636a40508df3181e373405d81eb01f24d740d483d3200a366c40b830d04d102ee05d80a0828f2d3c40c40bb8326023c0a780bb0b1610bc6cd82f10b1610bc6cd81d5082a38ac71994d30262051c0a48f6f06d610f40df8285163a300ca37428586fe1bec3ad85c88177053c0c9808f017637345b58e328177064c0a7828501760fac04782e525464f0c5b58e551a1e387c72d8e1102d2110c5134285829e064c04783371ede0fac57382e51c56387c1078e55254607ac1698284866f023c23e840b1b350bc617281d5058703cc05f414f8586053a11acf6f05ca08d495182f08587030c0c9808f08fa0b0c19b82b901d202ec0ea80f320960a8219bc0bb00865d42161c3eb0186064c047820f05863c9c7798df303d23dbc192c2d304690b0e04781f326ee1fc488e82c305a24a8c7b782f185a63b0c79681ad2be90b0e047819303e6030c10782351be90a16053845114da2de417280f084d357d46fc423585ca4a8c22880a716f1081e3358a630b85064e11a80a1029e09a41428207047e023c8d58e4507d63e2403381f325de1fb43f8880f223a064c76f8c9d1d2a06f408e95f505a24a8c7c74193990e307c9ae81931d29081e1428269029e08d4050808f23563c5c722803905aa019c1f58f6f040e070c91d4285846a11f4205426984d20a140a7808f1ede0b5c60c8e5684d30a140a782c3011e00ec7b782d728b21f7c8038269082a395496482ef05e109a604780a107d609a472a428585860a12186c42f0b12493c320864521250b0e161814f05aa08d4047847d1832102c72b42c3811e3f1c13ec3eb014108d60478f51011e35fc05780f5046a0b5411f80a108fa0a7415c8a7107d60a84030808f0a260b0c13e90f90faa1f84b478da684fb0184047849308e6330c65f8eaf1f8e18fc3219167023a09f2161c51321ca472424986330cd243e43ea87e11046369c00381a706ce4fac2b192bc8543598c345427d885e395a11ac08f014208d46a1925d08fa358c25495e5015e0a8407782e304fa2a2a11ac0a1015e023c23e80f50586119424b84a900ae1acc75782151dea06ac96e8633249e08d2161c0a10586023c7c542f1a38a3c9a150d2771a85081e9778f8883270c5478b416d80364b520aac4430c2608b2068c4d903ca034459b85dc829338446d480e30325028604780a11f85047601b81bd24764bba050c08f08fa052403382070f0e02840b6811d11da055419282a100720c32150cd431d863c9c01781a282ab10544768067098e023c0aa803902a23f1a0aacd4302aa3c9a0b6c0a1040e1e1c0a48067098e023c23e811d02da0bc41928df51dea3f1c17581f92cb60a82192d22f09aa50fc29e87772c564d3a178c0c3011e2d8c6fa411d8142484410340a18292019c055808f08b20bc40508eaf006e4fe43ef87e3200e401480582ef023a3bd2050c20701420524178814f25c6105403384c7011e0c94a8a8fc6864b39f4b7b8ead0072214208ec0f9187204743e442f18142081c3c3814900ce023c7a88cc31d5e37d499e82eb1afe19bc0b48b9f1cfe3f1a103c20702da052404782f11f150c3677a81a31f8d0bc601d8067098e023c23e81c5281e4b943ef81f3200e3f1c805829989aa0bbc34a862f2559081e103816d0292030c047847d1f1637d4025933d05d619bc338933f2cc62d8c31986f10e7a069c2578298855307e41b842a18db60dc214cc08f04d21fb488d886f2ad211b401a8d7c84d3019c04792ef19ba3bca103c2070292019c0478f8b1d5e4fe427e87df0fca401c815900b05de072ca8a8fc717f23f348788f6e840f05b4047847d040e598c7c580971afd08ce74a8d6328363e22103c08f267a37d20b6c0a1029f023c7a841498142023c23e8f5106ae) (q (ReplayFast.packedGroup 6 0x3dbc99e8e572e260c947a8434384520fac0c28e5706b608a45f38343030a37d477a96731f8d0dd62688b3307a50d0e114837507d60d0a1bac35b04522f9c0c29162868708a40c2834323563c5a1a1c35b04522f9c0c284d12356391476f8ddf1f1200e480887df016e0b4416a92a307a63cea114c1851f860d6c114933d030a395c7a8834326d63bd48de85751f8e0acc7b74343a67a3d4426884151ede3f1c0e381f30c0e1002151d36b1f8108a60c28fc3054606141ad84d100ae395c6fa804127721f7c114931a854706141ad82a323c60f3c7c542b3835e07a4265860708d6582a151c18506b60dd41598ddf1c8a3c5c7c384d105450ace1ad955500de128c85f81df0a8e06147b7835b09a2128c244806f217e561c31f955500924824a3c80f105660d0c1a397110ce20fbc399817e86eb06141ad84d103123c5c0c2835b09a206247c38ddf1c8a0a8e01c93b905464dac7c442a38fbe08a62529556831301bc9cb82a3253d06161ad8189267a010c8de818504522f9c1f5820f00ae38dc7118e3f1cc60b4c30581eb05ca4b542d98b7a845306141ad8189237a15d499e806f1cba38dc30882291c464dac2528e63217e38fc25e81eb0a4a582c84585d884534cf471b91bd012241142058c270b2616541ba41858a960d6c0c491bd0aea4cf404884d109820ef45f383eb0b12083c02b97130a3e06147ba8cdb1dfa10f40d684350926536c32a909d22ce11acb0382290c0218540b18fdb0e2e15ca235c819102e203c803942e886b0fac5f38efd19b63dd404884350c0218547ed92a30eb212948229447017229ba21ad4852c0d061602084c10122134403781850926536c85f84890caa149421a88b9117e208c3f99445018e002c193832b23be49c20c2d5512b6a2234319886f249e11ac053845109ee061228fcbe72e2602447688f5b1e6e06b43059011102e222c134822d28ca147c7b04185894a06121dec54b03120d6c1de936b08ca08e68de8239096910068a284a52aae205a1dec54b06b606248de8575267a024426884150b2a164c1de85571fa2334c305840128ca1a842498fd729b619541bac3750da1100620a835b0aae3f4430591bd09a2222c80388850801155e1ad8189267a46f42ba854b082a0ef42ab9045082a336c04885930b2a1b4435083751fb5155e308835b03124cf48de85750a9610541de84d103e6155caa684932aae205c45594cd2bd62be474745578aae222a1dec4c109a201bc7ab8f5b1e6e07cc0e384a5217e555c29288ab230657acac78163077a3a2a2abc611110a401c1ad91bd09a210022a5c35b0312152c2f28091079e391a2a5c35b03124cf42a58be707d646ac7a08ee31ece3e5cb8981ad0c16404440b96068a9713040c4933d01220d6c1e78f911e8218442a58ee303d233547b3454b8c22324c99e8f41012213440c184150a5a3d9c0f981c7228a205c88e95571122124caa64435898207cc30585d8880313042ba81f3168e51121e7d1bd09a20a8c02184a32e3a1b5a1bac75520410a8eac384a309124d4a0c4c35b054606241ba83cf17ce13440378e2328fe1f7c3f08885111a0f6420e8e6287b312f430595512bde124c29290be879f06246ce437587b2062615183eb0a960f3c1ad82a317ce5c4c01d84c109a201bcabe93f125ca4fec3ef8009200a0dd424990bf0a4a100477e81890aea103a200c60b08690dd659583752aa210047ed454b85460fac1ad82a317ce3804b89860b17ce36f4048957d1bb6404440b888b04d208b4aa88e070a3f10cc24987590c3e47aa1e7c2a307d60f3c260835b05462f9c02b9713007246ac7cb8ee3294a06ac00492e4879f0a8c03e83ce85470d6c9b5851f05460d6c2a58e5d09a201bc308940f0fbe1f94442902b1cc6129425e85772bd642fc70a8525215e539c2eb80f1067a2cda2a5c2a31b3914f603793f68a3f0a8c1ecc3d91c8d10d626093f10fbe401c4429445168a177a1d6cb2b21aa0b547ab42a386b64dac15186750a3e37ec00a80571fa23dc466882d9259607cc30592b703861f9488e8269045608b48a286a5086a0eb4a8c88de8a3f0a8c048835b09a201bc28f940f038a5ad43ef84932aae42fc246848900ae3dd429d853d01e242bc1fa81e328e63ae229ec30907a6474c16f87730f1d14ce022814c8a3f184426084d100de19d425290bf0a4a376c60b8c1b1c02071c0f9955729ae460c40b806500c609a411694cd086a0eb42d84519a7724f443ef84932aad0a8e1ad936b05463e441ecc35b00de129485f853b09a2122482280912aaa48ac2a3920928f203c419e83d91fd10a8e048835b09a201bc308851f094a42fc24485250a3207146df8f192aaa4d04844854103c6083c1518ec48a3314646e0451f898202441ad84d10a3e071401c80b127a21f7c249943f200e4014aab8ffd0a5b3e5c2838efc8a3f1844048835b09a201bc25290bf1bc6146625284892aaa4d0484485410bd2078c10782a315c207cc6dd450f89a2012425184892a4d141e0a295868a0732c4a8b44c781722b621d2c1c700820dacaf584fd0749086e0f9821a897718543058fb8895f0874560435b86b611a60508fa686b70284726805701420d6c2578f4900860b947b6846905a610f425d8faf07d653f49519713041e11445bc44bb818a0bbc17286a1096a19c47de87550039) (ReplayFast.packedGroup 6 0x6240fe8de3097a180ca3a888b1b3a115c01980ab00b6027c1308c1b011508a60f68e0083fb044c0fdc4d1012207e6a1f91d305be5ce494c81451fed07b6a5384a1002e549a0c4c02919f9046e0dd90108227044c0508fae82270284014811306ae07b408d84651e920ae414e80f50541046e089839106ae028408d81f90c1e0c6c0c441f9812202847c08caf1e923ed49678b9f082a1f94775902b2486574208dc3910052044c1ab81ed0142180c25e80391f023d2414e92cf05aa1f9c8698829092647b475283c309ee11cc3198dab0236001a0f6c0a11ae906c696e902b111a061616f8498822702840898deb014200a46ba81851c9a4b3c3ef900709821a8485d82ef03133ed45fc8fbc830b393496787df200e55aa094c28f2639044e0508faf005202846f5811302523d240508d751dd63ed4726900f0fbe401c2608299217504a60508faf014200e40948eeb201e06e43ef90111c9904a66978c631a19044e0508113030a38c47a381292d69061693a96f28227044c05084151f69044e0508f490142044c7d7415580b60542089c0a11f0215dc30184bd0072044c869849323da3a949248f3082270b647b6409f83f2180c9d7408b8936115c019805b0156180cab693af111a223c08981fb03fa21bc3eb94b708da50ec27c829f052e09049d04029830a2b9c04581850126136404f95cd00520c641f58155036200ec0f6844f1d863c9ca5280f9031239f20f6c02907d6022c7e3815503da0b540c2802907d60c6404f95cd0116024c26c8cbf1dea07ac0c4966c83db05540c2808b01263c241d9818500520c6404580931d9a0fac7a781eb02aa027c63491bd0aea573426c88e703123a120d8c0292356022c7c54189a37a129482294e702f6123420f82b70772509c2d992bc8053027c0458185012600a40aa81b103da06247928ec3281e1f7c3f2900520564dac1148f268313022c7e1808b013e4c6c0aa81850116027c0d88189259e1f9481587df200a07b40498ef504530a4407b966083db0554045809f005206c40c793f10fbe40140f68ef11d564d7415141eda7e21f9481587e30ffa1f7c802803b1dea3abc27e8c2c83630554014809f0116061404981b103da04141148f25281e1f948158291277e3c9a114c10501264b3c3f2902b1f8608a4148c0452b7613dc25294e702f60504246823587720ada0f6c155036200a404f808b030a01a40f68f251cfa154ca0784930fca42fc81585372bd63c9a0f6cfc303da08a69df8fc683db4b3c3f2902b2bd63aba0d8c08b030a06260498f5082ab022c6fa4029813e022c01481550312113c7928ec31e2e15f4287955503623c9c27b96491cf9062604f808b03123e2c0d8c4a323d90626014818905aa00e40aa809f0116063c05b87df0fca401481581b126d6022c7e341b1abb256ec27b95551dbe4d7474a418982aa027c0458185012631a47a68ecd1e765554251850f09ee3d3c8f691d901f23a120aac09f0116061426c81891f1500a60c2809f2b9a022c034809309b2303c6f88ddf2aaa561c2518507253e00a4287854702ae14242a0934f091a43cc6db8df323da106c39a82b7077e06bc30381db0f7a029c59d409f88d2022e02b818515ce02440c280690126136411481552b9a08d4045936b094a411485f848d0a4a14ec0d892cf0fbe1f943f088852056223404f83d903da3f4420f8291063f1a847ed42918a2a239430f8211063d07b603484a5217e14ec24684d929b64dacae6809101261844ae886a12ca21cf47ed8eb911ca539c1cf8211078e0efc148409f81264dac03484a5217e14940d892cf0fbe221404f8efc83633b447ad947f097a2ada045c235030a0554ae68229012201a426c807d26d6129485f852501164b3c16a87df110a06c43478f970a5a36e47e88a972aa906c6034809f897a182c0f6408b82aa06140348229046a129485f85250072024c26c83ad097a182c04580b10fbe2214af78ed0811701f40e2808b036206ac8d5809e875b12949b58f3f2aaa4a7c8d591ed09ee15d47aa8e890c2250aa18fc06901261afc18f9325266a1c642b9435b95f6036a1a1c4932ad90a4614886be846b05549b5818502aa08a403480931c02374c6de84bd0c1607ac25290bf0a4a57bc45f881d2c0e376a0aac0a1046a0fac7d783910142061411a835b259e1f9488e8093038a0c6c05086bf17f207940aa8fbc846b0e4411480a1046a4b3c3f2911d1f6a3bac305960b1ed908d61de8184845306149df82350082061418c8069079e0d0c1e98fd11bf612f430592cf075a1f7c249822887a718441e992cf0fbe1f9488e83ef2c1a0794200d4cd1ee90fbe442861100d212f423c43d38c2201a470084bd094a42fc292960d03ca47721a1c0690126374c7ab8f5b0c224ee425e8342879f061418c80a1077a0e4496787e5223a58340f283cf1f5a3dac30584b0879f1844a668f6c877b02841adc0931e9108d60c293bf030a0c640c1809100d2024c26c82352b9a06246f1852d1f223d0496784bd0c160d0e2bb83258a4e1f7a11ac3190126136405080911e9232bc6f58faf1f6a3e0416a8611038a15dc024814523ce528a114c885217e14940f6418586b606141148be706864cf48de83eb1ede15d410783251d8638ac7938f09035a07a4265846b04690c960c2834304520d6c5f383eb041e))) (q (ReplayFast.packedGroup 6 0x1344b3a8fc681a3134418886970ebe01d47fa81e5235e195432b943f1f864eec3ef888501a2124ca3e88d50a4a3f1c2bb86070bb503469dd87e5205644743ef8885038a33043af81e50f0e0054050809725ba564c31b863509ee13e40688fc70eee05f499040d18aee181cab485db0456052c29788a1117a1cfc7b74085810a015a064c1f3038609a2042c029014203246ba8029019233f40428be7019200a40758189045203420d8c5890b0e06120c4c029010a03242e840d180720ecc05980d10fbd03ae089808481a3345469b94951abd032606480d10721032626880d1010a02440648493093612246f1927f04d5032607584bd010a2f9c06880330052062412081b1057203bc0648a79094209820d8c0eb03620212130cd992d0e36d2120c08501a20624ae6842f0b12161c04881851bc5062607580d1010a06240d8c5cd06e906260648dd30bf22dc4319836c81d70344075808481a303440428091005202840c484932cc643946578ea50a260fac2398fb50c8618fc8b3842f153e39320c4c0d1010a02841208129036210bc0c441b18b0e16240488f81195e3d249a781b0848304a47a482d5257218cc0d8c6a1090d06267a481b11c9904a604882f681a30214089822902522f9c26880d10926126c24491bd01220624120900328c61fb43f092cf1e82439474542418b0e16240c28ee28313161c2c481851c8d03460c48be7048203448de4241984e31b40d8c05b251503461d985870b1212f4019910501a2434c3ef924f0c12401c73594631e050626268943f036104a604281130252134420783eb0b12161c66d81888453021410bc113005207f607a90b481a30244319934f01a20a747a041b1876613440198091220a1f8c438846d0c664b34938418981223e5c0c2d34f04d504a61f5849b1eb60b5495c8633249e0c7a089c3eb06e903469419288813f1344a1f8075235e0c4487d8655213e107c8c8927122b61bac33883450c3e1f0a042c0570052027c0428d86816b134405a40858252021404f8113012203440c28189092613442448f9126824a7c75a90031df6051496682168313016c9458f57030a024426881f91f2103460948085013e044c26880910052062472e95cd01a2124ca5f8f91253e085c07e8efa81a3397406895cd01225c647ab8f9105aa4a2c00586a120023f5c319866b09421d3ca5f871c81a3397425e84d11f224a7c2ba860b2aa242cc0684189810a027c0948185893612f4305865921a904a6042809f022604a426880911fa20614249849b091206220c2c05b25160614268943f012206260f68f90830b030cb868f568253044c04f81291cba0614089412989a239747e880b5862210bc9c8909e813f02d404f8085022600a409480391a2a134426085188253027c05a8085007200a468a84c127721f7c80390051ffa1abc6c640b5816a12f4042809f0072044c26893bd0926122424d84bd01224ee40e280fd27a21f7c48984932aae1cf47238e23028a19aa05ac611010a027c05a802901de0ae40fe81b100724ee43ef9007005203bc08984d101220624260805b20320bbc34c869703da0ae40118f5b025229f43d78a728313309c0c441b19f2e3d04350829d03623e7a0fec49b08ca5ad458f8e630d420a7473581b18c3a29f205ac6110612044c042809f005203b40d88493091a0b7c05a834e836300e418496f309a200a434a86570362434c168952083631344a1f80910982062672381ed1cc5027e0428113013e06240148039036215dc30184bd00ea355419292ce836315dc30184bd01a2042445c41898226021404f81850aee180c25e80d111721f849dd409f810a00e40898029013e59bc26883110d2e427c6c685ef0be218449dc81c5253e51f43f287e11ad2124c0d8409f8226021404f8185863600a4a45409f8c2213441888697213e079401c8675013e56dc2f782050be24a7c6dc93b928fa1f943f08493223a40ac44684e10956488c0c297151f3d06160c292dc813f0c8c01c8cd919ae4ee40e287e50fc24474815888d201a08b475c93411f2e126c96e95932b521e7435288dd0dbe4b7427c8635117a1cfc7ba40859bf6044c2688091010a57340c4809f03fa124c24d94bf1bc64a7c8f68dad042e453c6de4217828a165438e41fd813e15dc30184bd02260214014956d11162214b3780d180ea0c4487d80d1213d027e042811303fa184404f41fd8926592a04fc113010a02440c4803303fa00a410b80c90572027a10bc033042e0a746e94217805203d47db81e50d9a573403a8e010572378cb5c85e7264214dc53e8dbd1b720e8453d85610afa23dc40d814b113e2a020fed5cd09a2024418891af0d2e427c32b86551c021ddc0f285ef264217c41028611253e51f46de8db91bc6124c2be880d11ee36b427b817dac5605f4ae087190da104a607a862114f9027e07a84a114f102160898029010a03bc0c48d9d013e13fc09484c10066378c24d80c91c022ec43b885370c3a0f6a094c091183a08a204fc1fd1bc6126c04f8129180e301404541fd9ba60ae40648129092647b42f48726810b044c0c481fd1bc609046ce826100b6126c0198e011c0e183ca0a88032a9a4e9ca488dbd1b5a223444781e5042e087442e886f0fae4874aca846d010a0f346ed82490805098670085370c2250541d58dbc8483) (q (ReplayFast.packedGroup 6 0x52e38595bc8253014494741138b4a49443dd410f821e0fa4a34410f952a0fcc54e40eb80ea065c60540b595521d9c1f383f71529027e11b82e304e9025e1718022804f009c6af405d9c0e3654b868f9e8053550c011402789363d9a011c027004611a2013c02900ba025c05a8be7237a009c04f40b58f0e044a04bc029004635fc02e8097004e02d4014810f00ba025c07540b5804e46f404b802900ba03cc172923d256a02fa04bc05700ba1e1c26882eb0ce2106c33791bd016a025c0fc81b2812f01743c380b50046091c175866f0ce21bc4268943f237a15d4014859324f24d4c32a86950d221d7c094805b05de0bac04287871f8e132c80c87f11176025c24997530a4a07cc2f0409780b600cc1788097046504a672b802380ae061401480a11aea02840c2805d0046009c01481290572052c7b641978a8612420c4ce991f2e453c771418580ba02440118113004e00a48de8be7013f162404f4113a37a13441f582eb0ce250fc95191910caa472a011c02300ad02ce0b4805b1cfd008e01180b3014200a46ba40b380ba024405980b509aa103c2c6847f004600a40508113195e4d3c25a41139eda0ae408940b589aa11fc175943f016902ce013802300ba00a40508f6d01660ae40a5d4ed0227598c2548f49053a0b4c57b40b38142008c7d7802301660174175855f2341034602d950c81670174175866f0ce2028401180271eda021439e863300665ce418491a10dce1ccca0882310c5e069c84286930f521e9c308834b01660a54129825106d60fcc7078ea303e62e22059c82720560d847da4023804e0174011847f082a02cc014809f85ca03cc62d4023804e02cc02e80290046027c027934101a1027e02e82390047024402e809f005202cc011802700ba2d8c6c38d551ad234546c68d270792130427e8c5c81df01d460585490921008e059805d0052008c01380ef021f0b9407981dd017d03be02e80b301d7009c014855c817b012c07980bc816b0d7405a40d181e6442205ac66f210a19c2042c04b03a20302013cb6b00b9008e011805d01a202cc04281a70052408433482c2804702cc02e91bd01220344319809f010a164401386f10df21bdc338916b05a2008c05a402780ba01d401480b3237a1344a1f809101a20ae4319809f010a069c2c892790c5652fc62590990d2a1a442a185510a9214ec087854f24de4c941bf83cb0f5219c41688023004e06847b281bf1d2d034625a805c816b3d9c7c881cd1d31027e268943f0117051425a408589a250fc02e91bd0b2a16440c180b30aea024401480b50cde19c431986f10e7a421415c92790c56426434a869105de28e43d480d1013e02140458b091c7a0b4c71a40d180ea52fc18e8c4b0a86154429d83bb073e0dfc1e540b585ca0172045cb7128865c6c6358c671c6e022c7ad40238066126c5b895b5004502ce02e80910dce1344a1f82eb237a19c420d866f0de21d741ae80b303f606ca059c6710cde1bc40489028813f50fc048814524f218ac34a82ef1c8e130402d90190fda446c7cb83611f210216019849b08da21cc815873d07c60d8427b84fd07763ae202ec057010a028402e8fa680ef2a1454383e115110176042805d1be9017e8ca80b680bb00e402f8be700ba02147b782d900ee027c1f591bd0b12161c05980b5036e02dc3ef8e5720223f1a05acbe7188e31240c240b39dbe391479d8f89036e526462c409f8226017a03bc21700bf02146fa80b300ee00a402f82b9010a03a404f80ef1afe3dbc01c80b5196a32dc7298f4d1de231640db87df0fc6293480887d703c23f04a1d8053072902d67b781cf149a4d040f040b3810a3f0c02f8029013e0ae4077808501d20ecc7b7807709a200e405987df0fca40ac94f81cf149a065c53a84150aea248433a8cbf1986395c7e3814515ba0bcc53f86270e56199c46d80ea813f00a402f8085076635fc03b95cd010a017c65f8fc3220a1f9c3f2883f223a027c0428f51005203a40688f6e80ef021402e8f8a80bf0174042805f00ee377a02fc05d010a00a402f8d6300ef1e1c26881f880bf021402e8f8b177e3f0c01c80b30fca447403b8e5700b61344a1f878700be3bd40d1809f83da3f1a02fc0b30fbe401c20a805e80ef0c4405a909f1f8e0794303900d26823aba02ec0851bea00a402e80851afd0176042805d013e2f9c7a88ef5259e1f7c803814b00ee395a0a5c029010a01740fe809f9ede0b643c3809f17ce51643ef90071cae3bd403bd463085501760428df5010a00a46bf8085005201dc07482b900ba03bc02080a11f863d4472b82d5259e016c3f387df0fc61f9443090070fae4474a1d824f0926017c2e688d50a6e007c53d814b0a622294470818901d719d4351405f80b6085202ec02900ee0ae404280e9002a02847e18f5105aa44143f387e5107e447402e84931ede50c47e38f5101a23f0a02ecf5105aa44143f187e5223a1f5c3f38829107e0104ab9936d0016017402f824d074e03ac7e3948b0a6e0bbc07a8a7b066a10dc1c040eb9ede3d4416a80d18c0e0bfa03bc08501a23f0cb798e57092603ac46a8021188a0214b7984931cae03ac03b8fcd11aa007c88287e70fca218488e81899ede073c3a081891dea184caea41898b2205f63a089a3088207943fa840480ef235403b8537061e0eac106939e81d7) (ReplayFast.packedGroup 6 0x1d84220860d0f0a0bc43c281010ec23dbc220802305e6028477442f3959e07ac16394830ce216fc5a142f180462b3c5ee9483171a07acb538ee8857703f41328df505763dba163cacf15d20b0e2df8670856307ec10782b12c7a2e2215dc2931cad0ac60fd820f17190a8e220860d1bee070c1498e59012636049f887e5223a578c11781e503d605a477b95891d61028614380a08367183407e8785004618847b78441056206cc22882bb038e1d04151912517b622ac45a909110f220745ee8bdf0ec21ba43ae841b09720b0c72c84d31f520b1c5738d80858f125c9fa85d504d10b0e0f9826885773f1434e8f4c8547110430687850aee1d045ed909117ba1d841518df683670ac407e8f6f08821e14310860d004606cc1758acf05763f143b08bdd238e394c0f9850317190aee175878500462b3c22b8f6f088218342bb81c7224a22ac15d8761099228bc5ee884b0cf62f2c19f8aba8577071c99e80231b020ace15b91c71cb106ce15880fd1ede06cc7e14233a0ee03220d9c1b309921d8430680230aee071c89288ab116a22143f485dd03ca07cc15982332d4e0ea2119c093038e449445a87e904664eec8d88d428567071c9f88d9a836718340118fc51bee15dc0e3874103650ac607e8f6f00463e1c15881c705664cf46b182b7238e391215bc1f32ad64be413442b39f0e071c6ef9125116a1fa440e817901923c5c8d88e4485633cec34e8f8c854700eca55426581fa3e2a0d1cacf178903f635080fc81ff024c26993d91f6e0d6c185948307120aec1a940fd81fe03f430480230d36068c10b80230d36099499e82eb1b2648b408641a39bca3d0c99e82eb1ad64f0c74d8169229e3b940ea80bf01ca392402d92fb037e3da20a3d67f004a55e207fc7850c4203f430480230d3603fc0a381a31eb23cdc22880a70e822f6c8488bdf0dd21d7420d84d3011e3d2a0d1c69b0186068c8e3836e8347182425e9475021a2234319911b14a237f41b28ddc828f03fc34d8de5238e3d0a07fc69b01fe051c7ac8e3903e60a8c79b41478d36068c0a3933d1bfa367c6ee81f30547071c15189a2834712f43049475111a222c88d90072ad6397c1b28e40828f18246b08cff1b12345c22081c705d615dc0f98147045903fe25e8e491bca3e4c7a181f3267a35ac86387f1223a268c7b440fd834603fc011869b01fa0ac40478f4b09a63cdc0e193f10fca447413481eb02a63b4a158c69b012612f430480231eee070c9f887e1111a51d46c940fd8d36068c07f80231e86024c0478d6b1f0603f426981531dc9068e0d1869b004639a47bb82938192070c9b741a38d360a4207fc69b01fd06860d081a281ff0ac40118f9d042e030c25e86090046024c13982b327e203fc14942b3807612f49e8849b1b250ac601182b104e64fc43f2911d20560acc72f80c91ee50ace3c282f32d7d0ac61398e491ed23e4c06482a3915a4492150c1c505334f34489429781263d02148c0231f390a0e17284b50ce20b2c399908484cf008c31c426580460b1a130c0231f95096e3a08296848f0b7c36c423385b2574a10bc2171ea21a747e542239f8a18147e4414b8296567424842178d421a6c7af4215a38a0836717972e83431e043bd83850d6e42820bfc233231d057e58184af15a1044e089877915750466ae69666821f15f4159410d8936185a085c2e30d19041e21183f881df50141af408d8d9e0232067c79d03410316385817e8143134c0774099807e30b204bc703261902563819012811b1b041334077865243d2016c3ed108100a67d18d711ef9008e01181190046497c08780770052098483a8023021e00a403b8261005a112c1db9116805b0284011810f051e025c123875900ee0c0404a802d0cd218cc1069129062a423203bc02324be00a4050810f051e025c123874f0eb2008c10a903f223e03141118077195e033c04c808d020e1042067d11f207e136434a8107019e1042083c6412992043408381dc80ef043c0628023048e00a4050828f012e1c1403b8f6c818b085408782470602028404b80230cd2191c3198759018a5d0c10b40c58142043c04b82470eb200a43348fa71e9239347d78f6d087a0314195832717210266079903e812b191c14840778e9e5324111826504b60c0401686690f621e94349828321c2042c2138077012a023404c841102be13b42b542158142043c04b873d048e1d640118647060218cc14c8214853f3dd43058f6e85333e9c7da8f811bd63ebc2bb803b0c060a5e0e79222852318cc10b420d9902517c106410b82165322123c10f014200a4123428f8122327a123cfbd048e3d22130c393084a10841e2410b808e0ac412d810b230d097e1718670848f1a847d342418e0e1cd436884ef09d615ba11cc3c11ec5057e278815e8467156c91f42298926463cb31420d981a32046518ca5041a329a10bcfa71aea3ebc7da825f1f0108567b78dd71ed63dd47b1803b0782435a0afc15f0a7d083601d90d683fb0e5c35e917922e107ee0f996da83f3182cb0741138f3e1e4c55e410d821a07dc3b58112812f025c338412d825a0064b04410f80461e1c268943f2e8d01de087807683db35540b48e8a836700ec911415982b200aa0d1c1a317c21e845ed41a38f3a1e6c3cb8bd883431e243cd8bdc832f163c58d8b2707ce2c720c2c03b2171))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe26980750a7614dc1ad402d86ca0a441ba84bf0b32184477083810066391c02d8ee304ca15f40f49683290e4c1c3f6846b06e2004488d8823045a08ac2d4840d02de01fc016886904a50e062cc8ee10c2212fc1c0805b1dc609942be81e9260e1fb4235822d06e208ac34d8013223605bc28095fb0b524d6433286df07ce54ba1c0c6a71c510dd68e38b6306ea391c1c081a71d32016c047816926aa3e046ec8f9687033a6417580c1002e00cc02d8611011e07040b49355070252421c3c591081d0e067c094c31f2d0df617596ff01810dd61ba8e4700b607440d3808f1f023a646ec816926aa3e5a1bac08f06ea016c88f8f0f1e2a071c5b18e791bb205a49aa8f1886eb447c714436f8aee4f7a1b4c2872c390d966f18d6906ca0a441b4836f06ea4b2c3ef90070d3612fc0478e471f0201740aa90c704ca3e5c0f296a11dc50dd625f808f1ec638ec0e2869b02aa54947bc8f7503ca07a430e91b71da90dbe25f808f1e2a38a478781cf0d360554a928f1f1e3207940f4861d236e3b021b6c2df05950da614884bf011e4ef47c084930cea134ca6f862c86cb378c6b491b11ece073c8a187df200e391c5ff8237250d0d86308816922ae10cc9fc87e30fae1f7c803803700b62ffc04082ef23f50d7e07c803f0afa06bc218910b23e6087c82a435d974a2c2c05c8a9086af0b9425a86710c661cf4a048470848301a4330824101390d4e034820506d214ca1a7c205069e0b0467442ab838e181c15541f7846e45c402383dd000607dc8c3928e869f16448b6412d85da447c02391c5046e1c3c1068e2f03ba04b4386401d80864b5417284b50ce21d54324801d289a109c9c08321032a01b48dc42ab83e60aaca814219806e08621a3c047230e02721a2c57d037250a49f94329897e38e217bc4bd05ed0c962338006863f0dac0e48120863b023c7be431b811e393218cd00920f10c560478fb486231a7c734430f811e3eea185c08f00460a02184d36b1e910c069b5827a82b3122ca6f8158853710e414d833485ff30bc08a8e7a85f71d3c28842f789825b5a179cb3d1ce90bc6011961a842b085494742818d3e3eea11ac06f0086539c0bd81d1020a0a0409d841304690b1e047804f26863d22161c04311dd07b60f68e8b043638da15dcf570aee180cb998e8a856f023c7a442b38e12123a158c163055b182c10d42a383d63412145c08f1f0105560178154850b023c7d74283870e0c8213dc08f1bd5098ea3e9653213d04be071812e8273074493c813884c301bc27684e9263200aa12dc169144d0686792836b1d55055e269807528fa302c0ab85410a8e18ac0d0828a84830964893412f894e40eca5d90392096013c0349149205e098c80a940d050204bcbab42238aee071430394a28433072410c4217962609aa0d9d1f5106a148a0d0c41b0a821ee4120840e82ff1284a3e40cf8046085c05080cf267a0bac027933f105e069c0898f6f1afe0adc72b40cf819e044c0bf82610ec218340118785212202846fa8f6f24ba015c16c82df178905fe0bf876100461e1406790910e7a02840898fc31bea18142bb81c524462d9401c921300ad05fe0898260819f19dc06780a10f0e044c66181b2819f06843b081130142008c7e18df50aee1814067945d02fe3dba067c785159e19b40678be50c861e5c5698be28343008c0898cc701421e1c0d081b38a2652c433541a18226008c6fb8fc5044615dc33882e91ede3cac0bfc03904b505e61be934f227d044e07e860901421e14011869b2d7e110413d81a1212205e40bf8bdf0506178c0d98e0502260b6419f8245a38a015a0d9d33d031a4f0c133417f8f0a05fc836909b24ca015c5cd8bcf049209145eb8669176d05e639e869b0f0a5afc22086091faa071cab488b50fd205e45ef8283260a178c02b82d91c0a06cc81c428397be1e14a37811282f31e140bf906d2136499402b8b9b179e05e41228e0505d62eda13dc69b0046339404884650f0a188430d808f1f7609ac9a0863f0c863af420f81bf09a60adc31441a18c121e1413d963d034109ee3048785019e09ec1418be50f2e2f8a141c7890f1a2f8213dcad30c8619aa067c0cf2b0a2f6a133cd931e02453c75e4265899a4d12101c1af07464ca492a41b3867e0a0a050c0a103663f1a0fdc1c5281e40b413e41b38142099a0d1c2e501ff07542c58131017e439c0798b9901a6103a050c0a101fb008c10b40a18366183407e878500463dbc22080a1267a0bac9e181a30ec213240fd810101ca20dc99d80bf002e075407f8e9f055a3ba20fdc02305d62b3c9e18f6f03f6162c0ea82e721ce0a145cc8cb12a2e2d0c5dc83fd17a107ee7b7802322ca07ec10782c70561068e9e18d811d6206fc15940a185be06cc07e8265057602842c580231ede0a8c0d193110751068e3c28023159e04043b08f6f0882183400a81c304f6068c161820305e22ee458390310b7e06445d78bc907da2eca178c58b1ede0b6420791b109a63c82161c2f116f9068e56781a317ba2d945c681912a6a2f541f48bd284f73dbc0e1878500462b3c0808761088218340f281f503de562413d81e50ec20bc41618b0685e33dbc16c91b12d4e3c8213dc1e500462b3c04980c306462f748538acd15760d1c19f8ba31796427c13d83b119420bea050c2df22c6008c7b782a30202) (q (ReplayFast.packedGroup 6 0x14ec2a785490d0a571a0c4c05d002e37ec702808f1bd6134c03a84bf01a21844a3a888b110a3804b53862d03ca1154a72836481a3134c1b4405d802e126cb798e05002e126c02e96f304f5017600b849b2de6367400b849b01a2005c6fd849b08ca1a6c02e9683274e18746de81e5236d03be02d87d50fda50ecb619456805b03bc81f4017802e3d040168017031101e60e88158805b005c03c802d2cde0ada016c02d00f2005c15b8217291501e600b807903130b1c016407980f200b400b808f03123d247ad91bb0c1607b20c4c0171ba501e600b802d011e4aa47a4402d802e00b47ab407780ee093200bc0791ad201e40b78079005a005c02793431b0d005e3c38079005a361c25093430a2609ac00b801b057e055416f934f059a0f7415e40c5897a363a03cc023018a471c062802d00f206240c6808f1c85063618e808f296a3a4cb3181690062023c86c934705de3b740ea837c83130a140478e4d031a013c19c808f072e3a9203cc0c5005a01e41d38f9d296a062472381d51bb2162c1d58169075a1fc488e8f9703e6182c11581bf1ecd0eb602d945705de0df21d5cc030d363a720c4d4b518ea06221d3cf9100f3013c9a18e5d0942013c9a183a7207601e47e8816900b6182c97d81bf1ee10e9e027934326823ad218ac057220238fa062c023018903466ce80d11c01031601680c5062a378c0478f911f023e7419883a6875311545498210874f134c0a9802f1f2e580c77143a389a65a9c87b9203081d0cc6269841c862b03140168de31c8e023c7c88f81062a193ca92431583ca07cc47f8f9685331864a4b40c5805a0314142808f1f76023c3c3869b195e5be47de40c58532031210bc4a1042d031601680c5050a023c7dd82b39666023c12ec69b1f790316062878706c1031601680c5011e393413d808f050a016c18a95152a1a124c8728ea4818b00b43c380c482ab1c2c15940c5818a144c9a184a104d6006c02a82bf04ba187c198811300ae18a496587df200e4a1c5ff41139c02044c70340c5894237ec8c7929905be18fc72e8f710ce2055488287df200e2ffc17792850596008400d84550e6611d4062848e84bb18fc321851304ba44849a742bd8a2646ec9a181d90036485cb72905282ab015c16c8dfa805b00b46aa802d056e05540168f4082ab00b40aa8023057a0e862698075094251f403f80f5009e5c740ac42bdaaba0af2194c14520750af63c395cd09a6022ca4580f50b3207e42509341181651f40f185e9295a150452f4155805a53b40118e371ba605543c383611eb505560aa84c1065106d602a91c50c8e0b8c11b82bd04e100b60da802d02dd0a960478d7682df023c6ba402d805a06d414c816e8547463c91f82a5273505be0b780231b2505be0b7878705450d560e381c11a390a8e1b08d15009e4cfc0d386111b1a08a42bb888b1156169cb83956c8453401c6c681f304520dba0b7c78702dd07860f982a2831f07a40bb416f86c20d540768599268205bc0f0818f041e292c1d193f90fc20e821d1cd0303e634920b7d34106aa349c9fc87e102de0e866c68bed1a290d569a085990bd203b40f1891b19da184452f869b054e340430e8cfa845319eca2241d1891205120a1c05323924e24bb18142836b00b40da81d104520a66b5384d321ee480c94f419b83364a7a0e8c22905320e840278599267e07449a081dc83a34b8c027933f03a2069c250835509ee05bc7319227115e015c71f8e150ffa0dac0b4812480f3128403c94a687431e1c1148299009e4cfc0d382dd09420d5427b837500b60d849a68cdb24961a6c9c38fda872b08f4164429984521e1c14c82df0942307434d8e07253219c4321863f0e9e1b4491582bf06eb12848a3429984520e54017867506ea0b7c71f81cf0532398a1cac2290f0e12848f682df097e19d42cc85eb22861f7c80390bb05de4a1416580210036115411e847508ee123c06287330ce10dd6250941686c312841b04229845204048e38deb011e12fc9dd93bd0fce1f8c24988290ffa463c8f680571d4a05a47b682d90523440408f801109ee55647ff42298f0e0a440478e4d00b60dd4114954d1116401c94a4375811e18446578deb05d60dd41ca8056872f242c7754395809e023c0198ea502d25244249847706aa18fc915869b270e3ef21bac08f23da2d8c24996831dd50a4625f93bd09264eec8f6808f097e1f7c8038e4d1d4a42ec97182ef00ae4a649428633046239d47b641b5805a06d4011838105220dd2072c0e523ad0a463c384a128fa149414893bb0fbe22140e28611005e12f42bb89130f16175c0fa878908a50e06011830e8687180c25e87df0fc22214446834304c50dd68e38e0486cb12f43018bf0836b06d40164361899e122444a43319ef2044c7ba41b5836a1e1c076825300461304047833106c205549de8493052247b4753433180b6023c6f693411b5e05a473f8290836b06d41ba861106ca1304b41934509261fb41aa911b06610d96047836500464d0470b43759216008c1ba4079a3c201e49194375811e393c308803102d212841aa84f72bf64ca497841b58f0e06d40118f00836b0dd41c081b50723008c7dd438184a6016c0b48e7f00460a421bac02316c63af21b2c0231c9d0a4667288951fb1094e0118e6882df1644267929e805b35a41b291c70059) (ReplayFast.packedGroup 6 0x450c3f287e1223a2234077829f05ae03147ec40efa8ea12f420095c881d702bc02e832301ea3edc0f293d900ea134c00a808f0936008c2e696b91b72077c96e95930dc61a7c29b849114ba11549f4870309c6188c362852b242e0f7c45082e314aa22f4a21872d21fa3c02062c4bd21a6180c7ea40ad80463f62014c8850159009e02e816f002e0174077802708ca31d459980a11b29009e02e8d870046005c02e80ef0052009c8e382eb010a0d541758085011e11940628dd91a42598c82c40c58c2203143779679007e0d5a062c4571b1a0a9c68a402780ba009c6c340ad8aee597c9974027805203bc02e801708ca1e1c05680c519e6342401396b4818b008c05680c505be03ac67f8d8f00760a82075c45701d633ec1538cec81d70bdc00a940f0fbe08a4a0787e520561f7c442803b038e02a4308808f08ae344c5f485771226489c99785810e8613e43318679117a17740c685d6818b02b423280c52cc607b2062ccfd099e02b4a0796f30fbe124c8038d1504f6530a056c023011e03146798d611ab65a2425f80ac818b0c1c3168021044e03ac25f80c481d70c1c3168021044e006c118802521ee0f5c16f8b6f2362071c308808f015a33d46b98beb1a8200eca07857705b24f443f39733294620a46908467260211ba056c3070c5a008411384d3015a124ca6f40ad8c224164270888d0fc24fc40758cee8053017407780170052078416e91c703a2115c6c38d370046364c30895cb015a008c17b8671169e1cf43f688b90b5222ac802884b1ffa19e4b198d1283c307440ef820901da083c52581e11a6a07a4689420983a2008c87b83cd011e082c1048d33044a3622104c493079a082445c808f060e184413c8d8f054a12f413142798c22124c18384bf044a34d41318d2e844b124c11285ed03fe33d2112d6a728fa10a429d821084170824446820b2aa23612105c6112ada593c27042098fc2203c9f88cf12b5a33ea0e8c5551aba06b4699402981de00a400b82dd08ca4a6408596d9162e1bc4953402981de017400b8cfd05be008c0e88db903be00a4076827927e21f7c80390050412082c14c82d91aba34b468482251ff90a6614c8d4884170b7c8528a650b42361a104c4df0ad100a616f81d1092a124c6dc846509ae0c1c87b862d16de3fdc01080e103ca082c10483df27e21b243f2911d056e2354014969b1346356a15bc4490e3616920e8cdb9056e0744b798cf92d0633b215bc2df0046135c18390f70c5a2dbc010823d01c24afc04782b7269233d215bd6ed25b90a6634d8d4a84f7537c02c877f250909be9f887e520563b1c9c285aa83db023cb798cf483a35bcc678418985a2081a077cd5500bb017400b818903a207b463c80ee842f1d64acb40ef80ba008c0c480ef03da005c23282171baa04340508f60842f01740c481ed002e39cc01180ef021a374a0c4c08f03da017400b849b0312085c079903d207e3cdc63a85d31c623a0c783837f268e06fc1b58ecb03aa294a0c4c023011e07b402e826f18ea3d2a04dc585053223fc04d8517031109be0f6808f00ba005c24d8c751b962c347394217885a07b2101c2ed04dd07b602e8f57002e01740f6820303f2126c01a802301de13cca3a420380ba005c24d821704f6133c1c381ed00ba005c10b820301e6126c13d84cf082e317a101c49b04f63764101427b811e416474142038936080c82c8e6c8407023c101802300ea135c29b849108aa105c1729216840715f430882031d05085e0f6805d00961514ab084d7082e0b945b79217004208f4011808f26923d220f6c05d002e374c7ab8023093658ec9de41d19ec21194050417380463d7a0adc051238a027c1b9817281df12fc25e8f5c80bb03bc8e380ef00ba005c011842d011e0e8c4318b33097651d444687e104f64fc40e18f6c821b126c10940ef80ba005c24d815b01de074417593c303da013417394fd034e085c0b482b7021a5544305914f0c66224c70e967b103a446471342b780463994874869b1ccd085e70996cd021907b617593c30936398caa8888d111e02243eb8e1525b600240b4831483a303bc0ad805d002e126c02d82eb2786543475c8169096e1b72077c0ef00ba31d418d40ef802e01740ad808f00460bac9e180ef18ea3a9c0b496cd0db903be30c8c7505d64f0c01a849b166607440ea94fd278e02fc00d84f715e652dc19f886f01dd0746047849b03a24d1c86141d1811e39bc75486152829056e00b849b2de6056a0c6c8a111c5056e0ad805d02272ccc089415b802e126cb79815a83133bbcabf415b80ba023c63a8dea81a3008c702405d80ba471c068413d80ea3edc03f835b092211540ad40d18046034402e8017027a39a40c488031c290626175804b16c64cfc0d384bf006a126c30893a5111a21bc23686331c46446c2be9562827b005c02e80d1006a126c2e78871111e5532068ce5d01a2005c02d849b0b79034600b805d0f0e39740478faf099e0344669974681a3023c7d784cf05d6126c232840f1bb23bec9a381e91d6a52040b1929917820dea02ec02300ba005c24d87870312063489c81d11d7a0c3c06880eb89a601d4b5390f70c5a10a4b16801b08aa537c07584910aa2552c09e41d1893612fc9de418d9faa023c7d780d109a601d404796772d4e43dc31682df16de10a422a94df0922))) (q (ReplayFast.packedGroup 6 0x3e6416f82a080c700340118fd500c6009c00b8079014200340118fdf1fb21d6430f92a32ce60b441038f0080f3003413c4063801a008c00b8f9300c6028411340638046003400b808f18ea3e0a013c007267a0344006c69f004e018c055800d08ae02ea006c0ab00f2018c013869f0982005c7828f3f00720a9c006815080f3018c34f802700f2115c05580bb854e3d6a055c69f004e02ac7ab407980c61a7c01380ab011e13040118017000e01f42fe8f3f017637240f982a7001a004c22d94d716a64c1c24e8ec9110208d482d8e810a5e059473f40638d3e099c013c0c3022601e4b7984df08ae009c00b8007011e130403181c5281e0a9c3ef87e51f6a401c802902b00de0b7c7fe827d1dfa3ae40bd82610a65018e08980ab0982015c06180792de6137c01d801508ae009c0478fd119a2018c7b84079804e044c055801700ae3e4403c8f96804f06c4089808f0156005c00384c100ae4dac7d7940f0fbe40148038ffd0fca44740e280c32de6137c249803b0d3602446578fbd1dd6187416f823903f60b64752804502f64f2456481611fd2418c0138059176e087497241618a7208040b04113800e4cf4089845703c202ac70082a71bf50786003933d0601044e003933d03c102ae34d869f011e1304140811301563d840f68457002a00ec10984df00ae3d6c63580631e6d07b634f81ed0157030c08980ab2de6137c01d801508ae0a0434d808f09822ccc7bc81c327e21f7c44280571fb607ccb1380628157044c140869b011e130400b8b331e3e098c7cd8c9b19323de401c81f30386018c00692e480c707cc05581c325964b943ef87e500c601948038885223a032caf182f90cf61a0421d857e8227044c1e8869f1ba6044e1408007267a044a140c281000e4dac1594281811e31d405d427b804618443058fd284f3001c9b5838084cf023c184800684c7005c003860b0c2a3e149b58f9a84c32f0433742078b16081a129c447060a0d2a114c1c90241089e5998fa0844b4dac799420ba5aa37640ee420983d24b92090c36b007604940908467002239d20fcc00700de030c057801726d61294a738f9925ea0ac474d41ed802e3d020f0c0171bc5073e9198490836b13f41af41b1800e4dac00b828a82731454b114109855e011c8df82db265a44a200bc023000e46ac00b408b85023d2a02ec4d709cd005e00b828500ba005c045808f01771a7c7a4408b802e001c04780bb0116042490882fe8213023c25f8091000e012401c93d104ba124c6578ea5233e11d4b6c863f05f5022e0e2808f000e4cf425f811103c6022c1518f6d05b20dac1a695b28177005c0478007267a37aa045c4bf0546015a02ec017061d009e2198447089217d200bc0070092024400b808b1faa1a7c00384a3233e190c31f809100de055402495552436017407882610da24934013808b2b9238d40fc8f5503e602ec40b91ed1d0e4b5417281a70456058c8798feb25b25a54012823b0a4a0cdc40a838519623b3c190951a8177401ca2282ef25aa0b9416581a707ba4044767408b8122001c0248017000e128c8cf86430c7e555427b921b00ba009c048806f02aa03c40458109035e02ea084cf5f05ee0c4462e8fd8817707040e38edb02723a42045c0070946467c321863f012201bc0aa80492aaa486c02e80f104c21b4434f869b21da3d8202ec0070122128c8cf86430c7e486caaa806f02aa012416f826100ba1b44b4a854721e60cf41b687332db101e601c810917d9017622a92c52465009e9b580078046023c00380271f75001e003802300b9005e250934100ea134c03c8476800f001c0458016806b08dc8e2820d1c5e0a0c9524017806a005c19182e5298e0782045c0072b9a134c0118091006a005c19181e101160e82003c035002e0c8c01181b1018607840da82f12886016c011802f00ae4b3c16a928b0fce1f7c3f184931052401c3fe91d51eee4d0475e836b01762d3400341b1812207840d8803505e2005a0d8c1b1004600d4188801683635734269929f0362134c94f8575004600d400b869f1faa3ddc16b94fb039e1f8444683611fb2180cab683432946124c27b94ad1815078601a8017004615320e8c01f00b24bfc88340ff8a2e03fa0b7d47f03d20c6207fc58b03a60414028882d239e4e2497b95f9073d03be2698152806b008c01a805d9b26009e34f8026806b00d4185805c818b12dc43a4035818a0744077816f00ba0c8c01a849b03c203cc0f6846d0c660b9491e936901fe5b920f6c49b004621c4596888f2aa239920f0cc7502dd074606280ef02de01741918023085a0b949e180ff04ce3f620c6d171238a103c213928c818b031407780d082df03bc0b780231fa905be07780c5004638140b784dd095600d424d802305ca19c45af873d034e52bc90384fd2b4905be25b8035093611b4438888f2749043626993d9213e03d4172840f24060b2a062c05d011e008c062828081d70b8c8b891c5251e027c5b784272b85031602e802301d6031402e816f05ae0cc47ba84bd021a008c35088d882df031402e849b257218cc01186a1249e2362077c69f00b9031602e8023018a03ae34f80eb05ae390401a849b09820c9c19787eb217503ae24d9105006a1f7c80387e30fae094c35d8bfe818b02bc02e8323006a126c01180f51f6e0794075869f04e6) (q (ReplayFast.packedGroup 6 0x9d2067c5cd019d04be049812e811b1b1c046439984764b121cbc593295105f60e3817c861b00fc1864391ad3a546a13ac1cd0a51026627e809884e309c492282748317190c29091c8819b401c80280cd07fe062a1c2d6f305750a4616c84c30fce1f8c41487fd052107260e496f30243130c9688120863f00e418f4381887a0b4c19a435d82d20d721becc310842127a1aec03300b60a7494b41ad86fe1bd437d95f280f307a40d6807926660d721b9c1e9044d0da61cc865b28710d9648281a1a2e20f5c0fb4007800e0682074c00701d1064e003819286c3001cad7435f800e3f2a1abc00717dd0d560038cb6869b001c7b7434b800e303a1a3c0071bed0d0e0038cb88673001c6504331800e3152197c00719910cb60038cf68657001c6db4327800e37e218ec0071d5d0c6e0038cca8633001c6634315800e32ea188c0071e750c3e0038f528617001c7a64309800e3192180c0071be10bfe0038fc285f7001c7e042f7800e37ca178c0071af90b9e0038d6285bb001c64242c7800e3dea15fc0071f110af60038f8e8577001c7c542b7800e3912159c0071d290ac60038c86855b001c61a42a7800e3ab2152c0071d610a8e0038eaa8543001c691429f800e36a214cc0071d650a5e0038c368517001c7424285800e3e32141c0071f910a060038d8084ff001c7e2427d800e3f3a13dc0071e9d09e60038ef484db001c76f4267800e39c2131c0071ded09860038ec284bb001c7794253800e3bc211cc0071df108d60038d30844f001c7744225800e3b3210dc0071ea1084e0038d7e841b001c7e34207800e3f32100c007198507fe0038fa883f7001c7d241f9800e3a7a0f6c0071add07860038f208363001c7d34189800e37a20b9c0071f4505960038f4482af001c6514155800e3eaa0a8c0071af504e60038d82826b001c6a84113800e3c5a087c0071e4d03460038f088177001c79640ad800e350a055c0071e4902460038e7c811f001c6e1408b800e3caa036c00718ad01ae0038dde80c7001c6e64029800e37d2013c0071821005e0038e10801b395c003c00d0046005c00380291f3a39a4034808f1f76134c0138e050076018c7ea93b90c221f7c3f2888520564dac2528fd928fa537c25e95eb0a4a3af4af785331e01018e0148023004e3814003800d1cd2024c7af808f1f76005c7ce8ce50122018ca2c87df26d612944428fd928fa12f430585250d4257bc7ef806d1e01018e0148023004e38140068e69000e024c7af808f1f76134c16a818d00ad009e0148023001a009c73440298d3e018c0488023000e01ac0148069012631b40478f4926d612942698f5b29be07fc34d8ed11ec214cc15d806d8b16187c9cc813902ae493a014c06b00c602bc0068017000e01f471b8b1f08ba124c726806d0d560034003936b1cc615dc301806f00c600ec22b80a9097e4ee4b9981ff0fbe38540148e230a4a4c64299406d801a001c03180af002e1174726936b1cc607fc711858b0d3639ac95187590c3e0622035c00d002e001c14b8e4680c71a7c003806315ce01aa031c00704fe018a035c00d000e018c99e8e3680c700346ce402795ce001a00ec2df162d003601380af0186003419180f10115003601380af003a00340618023000e018c037936b094a4bd40b1817b00d601b413d84e527e21f9488e92fd1fb101b600e80231ebe018c003800d018601bc01380af094a4bd40bd816326d6007401182e9254617ec7ec821b1d7901ae013801d001a008c00b80071e860abc0fc4063811e00741c8402780da023c00e800d0046001c03582ed00c64f0c04280ab004e4dac7ec8fd501763dda013c01d00462abc01340ab80da008c00b854c80c7003403582ed00da0c8c031406d803a001c011806b267a3d7a035c01d01a1009e7d896831dd90076013800d0186007405780f100d90076055801d001a01ac055c0270909022e006806d85c601b4031406b85da01aa036c007001a011c06180910046471411b820d1c5e09b41908399073601b409a8346803b0034013800701860072035d3c3004e018e003800d008e030c0118034804f009c00682e9000e0abc04780c30122018cb7984930116539c8318caf004201b403595f1073e094c12e408b80c6030c01396f30926022c00682e9000e4cf4055806f02aa4bd40488007238a0c14b7440ab811e571430881fb1d49022e00682e9000e0abc04792a30116539c12e408b80c6030c01396f30926003417492a3000e4cf4047825d00de4dac97a81630d363afc1568fda80c7009c00682e9000e0abc047801700c63e047c8936b29ce3e5c74c80370541018e00682e9002e4a8c8c24027800e4cf420c800c803b008c096400d801a008c05586a11fbe02ac061800d004e007403180af01e2008c0038057259e0b543ef87e5200e4474045936b0a7a02b430581f3256e5114005832b065a40041168633249e1392045c08f011502ee0878f0080f329a45ba401d8186003401380790156005c0508023003a001a055c027001a05ca00ed61b003a3f7a045c0230115018e01180170a9a3d0a013c00d0046005c191802700c602ac05d80a10d4a237c4518fd90982503c3ef900729c2221404781f316020d9427c852e8177018c01380ab2d6a00340118225000d02ae0138063004600340478017000e3e0c78e936b0072) (ReplayFast.packedGroup 6 0x3fc056405fa7721f7c4429007099a0a0201bc077082e028c06382d5006e06f41dd403780ee031c16a8417023a017c01b81bd016e1f7c803815f05ce4dac084415f80ee105c06382d5006e06f405b87df200e540c266819d0419031e0518417099a01dc02f81131fc206f43ef8289200e0784a81819d021d028e6a3823700ee105c08e9023206a016406380a3051e07b40ab8047034200aa051c0c7082e01dc83c81e52046016408e805f0146540c1a1831506ca0bc2084d503057d031e20b807720f207948118059023a017cb89837301474dac47f816b05cd01de011835f099a028c7f087df0fca401c81594e1018e0d340ce815f00ee0424af5820c82133f843f187fd0fbe401c0de8787023a00dc08880c306160bec0a8835525de0d940058009000e02ac73a812708ce5bca03bc34d1fc21f8c3fe87df200e06f43c3811d004600dc08880af018601dc07881350612042413d84a506ca0dac97783f5001600241798a9880ef0d34599820d1fc21f7c80387e7105200540de811d006e0a4c977938f02720cbc18d800b05de0d941b680bb079a0b641b580772a21057e7f087df200a401c088971302be032c1e083f305de063cb398293166608e20cecfe10fbe401c08e8111015e4dac267841d03c605ac0a881d102bd063e12e824707c5057e7f087e5205604740c795eb02bd05ae9b588d521d605420afc23526d60972063c0c70f0e04740118111018604247f087df200e133408e8057026f47148b8823705de0c141e69019201653fc02c81ed02ae089c02381f70055042609a839b01a1031e10d80a3047e3f843f38861037a044405780c3069a0b641b581090392031c16f8136818f030c0518fe1069a07240b5836b05b213343ef900729c21f9c4148015023a00dc9bb80c701960ce4005806505f22124981824c826f079410e9159059a0094ad84109837a044405780c303b20b7c57f837729d2432c1db815e81471e1c02f803702220c44084811301460b1c1d082df037a1f9c3ef882910c2401c80582ef250a0db411883cd069a0b641b58fff270a101a051c05f0212044c08e82e7056206f4266803700de12949b582bf03e60b7c1cc81370fda032c97782ef00164a141b6801b1fc21f9c3ef8829202209b41eb834d266a0b641b59337014504de01b81110fc20e82084c05f2432042409b82c68213047402f82e7022202bc061806f094a042497a411d823a086c02d8fe10fbe401c0118418823b047402f82ba823b030cb79802302d23f843ef87e3200e1ff41a6822906be133485d82ef0489017e02f811d26fe084a08ec11d00ce017c01b8111033a16648d585132d260d5c05681ed07fa09ac178863f0c86459c9cc8139069a08cc1d0419d823a019c01b805f042a0a44253804908ea13dc0ce913f0c660f6a148c06700b213340a881ed2772529c3ef82f1200e2214140c6070aee07cc1b78689271d06760f080ab26d62c04087411d842a133402f8037023a02b403681bd050246ac13080ab27724b943ef81e5200e40641778390823b0854266805f006e04440de8281033a46ac28982350b160d341d0939905b20dac3f38139023a218422082f1267210220cec21500be06742538212850306f401b8208833b06f42668037022202bc1a681e307420b641b582910fce1f7c4309007200a12b481180c72032079410e82ef08060f341b6819d0449085602f8023050244fc9bf84a7009218cc045841508e9017e011803700b6106c10a81bd02d2107c045830f053a017a20fc41b043605a410a805b006e408c3f787d72886020210ac41b0046085220dcd4700460d7c05780c300fa03b426690bb05de01f497182df073254821bac5092d65051e0a3927924561b4494f8375187e136a20cd02306bd051e35b86c507ba051a20bc02306bd10561a684f704310a26b5190348007011408282df22e208dc8e283d7000657c41444119820a0c1c16f90f70c5a5a9c5b781190322006c9c4419b89a643dc0cd96a688270a0c08081fa82bb573426990f70c5a5a9c21482110712057422a92f288230d5401682e501560b4c14e80870faa1f6c411883f04a21a1c19a440d85ae462a009d4a50026595a0d7c1c1035d0dee20682e682db0b940ee816d06f5103608982c7053a0184127425180660a74916825088170414b3f83cd07ba100c288917488030a7401987d7104a557c9b643ff888610f45ce4055a47e191c02a82e3046e01c413842a9887a03ac19a8683210d056e14e82d501d719ec19a407180a2056c03880ea8377132c0dd82a8826704cc0a043978a6a0e5a1fec151255207b21fcc1c306990fce23082a2835f06bc13343ef993a0fae01d92e704f10f7e22880a707bd0fa6865844c87cb115c444433787720cda1f1c0f9035251b21efc4c716f10f6e0058e7506990f66005825480bf0b5402f824e842b030c10a43d38de218ac32443d188be103a1e7c7fd25e10f2e4878d36879320141a643c5aa060a9a1e1c3e508890f0601d830b044a59cc973827b18ea05921deca8906fa2a0a1ddc1b100ae40d401c923a85930b2490b8f1b0dfe05321d6c1af038a0caa1b9d03506e641e210ac0550c8e08521d5d2e704d90e9e13c967304190e861a696f114c1033680294d101990e6e023803585c600d209ec4d302790c360e6830c85370b4c14d4275887e)))) (q (q (ReplayFast.packedGroup 6 0xf41b5843d038e010c169841705ea133404e8821104e20948039005223a217c41d902320f253847fe840908060a6c19a8059001201940f8873f06b20f54093885909fa16743fb8333094e0b7204ec2d3013a0044033409d807a0dac21e81c705a6105c09380670016408c3f6885d0812166c2ce8564810700d41534067896e3ffa01bc3950da100d600f8023082e133401a82e500ce01f402d808315f2376401b8399013a08f457982ef20321fbc3eb865f0c6218fcb3192db063900de57c818300b601f417284cd018603cca63923d15e60bbc80c87ef0fae030401b80a303f20d740b240c180fa0acc188816906f5028e9ad8037203a0a2a04ec01f01065b6425a86f10b220b94a02864906ea02743a782010da1027602d834d099a166484283dd059a0b2c01282ef034a40640f287f1223a268c103408380b6007c17284cd0b32596c04182cb079a09e40f483708107007c17280c300fa166402681dd017a012c92d801d047a58ac02d834d280a1334177833f203212d4b6c87f10de2447404e82790106081a04ec61d2d025b1a041c1e91345019e00f8417006a0b9426680230b32030c033804d03ba58ac025807b267a484404183830591020e00f84cd0b32030c02681dd2c5601ec2cc80c3009a07740bd9211178212d203dc599018601340ee965b069a0b94a028357046a02f42be81e9003a11ac4d1823d02724a64b6c86f12d8d013617280c1026202fc00d804c80cf007c57c831d006a084c02b801f267a105c1a6806700ef0b4c10d4067869a007c99e81c700ce01be21e821a80cf007c99e821b069a0dac00f8dd905ca06c402fd0350fda19c442e96ae806b007c176903f004616640618035010a08dc01c804d803a03ca01ac01f00461664061911f03ba0bb481f804d225a45c411b8039006a082c181833d032a4a94015838900f500e699e812c806f01f413081e116c64d6c048401f800200a2001c04d0069000620b84cd0cea000403b8003014658ac01b815106ae5a4c04d86190a2e55fc0f68c610ea6019c11a8243003e0b9a01bc0390146000c20b8675000201dc01b809b05fd00de06180a3000201dc01b86190a2e318431e87872c5655fc3a982432cc60e1201bc2ff000700dc18e8003082e13349dd87df200e42ec17791c50186000403b841700b600e402f93bb0fbe401c26690bb05de09e401781c525ca07943c3867500de01b416f8399250a008400d823d269203240f08a5b022501be20b84cd00b600bc0e292e503ca030c00080770072017c9dd87df200e42ec17782790b220d3408287e5223a1f8c3eb87e710c202bc07687870cea0b640be806f013a146c029818b23da4724249863f0106058c10e82010815027615882bd05be0e649e493010c3a292410f8a8c80df5bcc16f8399250a008411e93492bc9017e20b84cd005e016c0dc82088073086c20b84cd05ea031c3cc401f83560272001c2130003105c000805701e20bfc001803900bd000e001800100ad000e001936b0419000e051801f0186484400184930709000e0519211003e1e1c0d880030576080410683eb02c24f247f44003803e418c010928505de402c3f687e125960d32000c10901e2007c01b80010546094c1aa87870005000600f8001021213343c3807d038a01bc9bf81370fda1f849f882b1000609b2037c1c5003e0004266878700fa00dc03787ed026d01be3f093f126fe0aca000c01f055e03c401b80af018601bc252936b29ce4bd4153909502c6017c0009354821300dc18e801f05b6011c11b81830f0e030caf8810923860e641f4830504ae0e7a084c18303f903c605180f1193a042a078d1ab0576028c64e80f126d60e9a078c0a301e20fbc0d840f1a356028c64e80f100720eac16340f1822607849fe8260813b00ec104401f813a007c0998023006e0a94145809105aa4b3c22287df03f2401c9b583c4813b007c09980af018603c429e81090362008c10d835f013a0a22084c0af018603c429e8133193a0fac01181ff02ca05bc775409d804607141e18272803f007c01180c30735007e0bd80af018603c417180470046030c0848237003e4b6404e41338576051c01b84a7026647b41534133a356030c05780f1026600dc9b58143051607e481a87ed0fc20a8c9dc937f032504ce0118037015e030c07882a5050a405c022817b094e146c00f80a50266438a0a3c023006e051c15282b323560a8c580805f09ee48fc0c94147818602bc07882bb028705ec0228463202e129c28d801f014a0cdc0a0411d8a160e5a084d1c5046e38bc015828d064103fe16c81b71b4d01de03b820c81930414942818b047a051a03bc077082e13340f9834d038650ca051c037063901deb49803705420d5c1788417099a030c0f9834d014601dc0e182e700760a4c02f92e502720544033861f0a2e56245a481d303da172c6588175027e03fc3ab837880ef00dc150851b00ee04d4b498357082e19d406180a3020a050c16f818b268240a424040a3869a070c17881f3015e030c0768077026a105c2668235041e0f2c2c1846b03be0324599813880ef105c17895030fda1f840f98675018601dc0f684db00ce028c11a81ab0292031e16b834c81475a4c01b82a106ae028c173851b028a4722051c4cd079101deb49803705420d5c9a082e72ce6503c967823502a2) (q (ReplayFast.packedGroup 6 0xaea03ccbcd001901ae02491e880cb17ac0e0829e80bf090405a400d80020032010c0930b32084c8e3805323620b7c08881690382017c1a681e3004206240f0836b05b252e2010c599238e024c0298111004601940f1834d0c5a084c16f91b109a6066c01081c102d21154a6f8491092615449b08ac100d60b640894065a38e1664049805300be18b411e823b004243dc011806500f2134cb53934908520ea203cc18902ee089a02fc02300bd0196316802100460c1c0f296a701c2135c20981eb00b3098c080822680a700cc15d82130066016418e802300a647b49a0851b08f6124c31994d900f2019410d407986460ae4033807900ae01849b687d50fc249ec0144079831207849dd82d508021f8a033c34d05ca510c011805706be0b4c2008b95107601e202cc059052e23b4158405985c65c9402a82ba806700cc033821300b201ec14b802d012101ee57c804b24b60b8402b405988ca016414781f90312055c0f081c500e2598ca8e40598052125c0118457015200540e293bb2b264b743ef87e309f213ec31988790fae09dc991829502ce01ec09482ad00b20a9203dc87909f613e424b84570662022c02cc84f098a5374adc884b2ab619342bd80948067019c019821300b21f7c41c87d310424eec10d901d03120b941a682d3000a1a1c128405980ce00cc1098059043601ec07a834d05a606c414e8497018901ee43c807f053a08fc03d82d3069901fe01182e5069a0d1c0c4849729ba40743ed883f00f319fc0024059847e019c0198023042602a405793bb01ea1f9c3f4883f00f20a7416a926903f207fc03d834d000a10f4154815b044e1a0c1f2805903f501ee5b78a71056a0ee41df83c7150a2a241ff8a8e80f300cc10d40678066084c033831d043602bc07a807509a60374177940f0fce1f7c3f2883f200a447403c8005069901e6011807900ea134c06e82ef00f60b441a6843d28860cd203dc1c500ea134c06d81e500f65ae41a6810f0c0e12c203dc07509a6036c0f2807f04c212448e68455226d01e6269807501ba0c4cae682e3046e0144b92814d00e201fc0e7406780660c7403382e50051019e08684d308ca019c162802915f21b82033c10d06260bbc26980750046084c8b882cd047a4d24033806301ea023c17b80db0c0e07941a694cd107a0012033c31300ea0b3411e934922e25c942698af9081e019c398916080cf134c03a85970d7211540a5403380ce0c7403a95cd0f0e0c1c011862d21ee0b7c11d823d269200cc0ae4067804601960d8805f82020d7a02dc1f900460404152405989ae0814a7a95aa8067047408c83dd0a3a00da018c0310065013603a84d30942056201cc001002e13f415b401f835e094c0d482a2803b10f41a64003837e0dac58e80b91755000600f80010006030c00e803905ca02fc09880f28087114458e4039869a07540eb81a7003a008c06182e500720a94145826705ea0b4c21e81e900f20ef41c692a307bd00e611f81d7006a0b941a681d5034e007401180c306d6010c131822505a610f401c805f2e2631d41134043869a0dac01e823f03ae00d417281d5003a030c0f48039009a2ddc53580f32356010c5c080a707f61d645c1404d8046030c1c6820f15e631d411891f902c9010e22893330eb219cc5c1958307e24f6c5bf403985a610f45bb9333175500d695780e70cd50076011835f003a0bac9e1831c803b0bac01a801d2b1a0aea00ec1d50046030c00e403588ca030c011803503aa007600e8025047a5b6417593c30f0e4cf43ad87530b7216fc2e0840f00721b441ce838b0302514a01cc08d09ea14d426d4035869a06fc1b582eb25464f0c11f933f21ce006c02681ad297a4a6c25a877d2db22ca433e83d31649000602b80010052053c001c00305fd00ce0b48122800b0a741c04003800200a4001933d006a001418e821301660832002c00300964cfc0d382eb010a4cf420b801d046e001413080ad0afa099401a87ed021e181c5a740058006012c99e933b069a0bac042933f034e00740128231082e133401c8033046a01ec01a857d03d211ac066850b05e22084303822b2532058cb6c863302824f4c1b3836d04aa0bbc00292c2806709e4019805b082e1334061857d03d203341b88821079a0db419f92990c6609541f08b79006a083a01cc00300964cf41a682eb010a4cfc0d38035082e13341b097130072401c06690c7046900e610688ab102e181c11683fb2ad1000e01c8af9000500e601a834d0086105c01c82f50006008c2cc80c304ba0b9405e812d2e26083c032843d05a62de41be8078808700e420b82ab069900e60018417099a008c2cc80c3069a00d457c82e5240e09ec1b08225017a069c0f9811b025a484423588211156181c0688311045a0104ab4873d07ce0fdc1fd866b037618cc1ec4003800600e4068828b006a09ec0598135008607cc1848787069a105c266859905ca4b540ee805925de032c00482ef074a0b2c18883dd02f101663038577039a0c243c387ed0fe20ebc88e88bb062209a42ee913f02f23d843af93530b8900e6001828b006a09ec059813500461664061803880070d3401180c300b2000c032c417055600d40874059882e0bd41a6802301860b4c02c80f3087a0b941de405985a6105c155808300b220043fc8829200e408c005806680b3) (ReplayFast.packedGroup 6 0x162c2d78b2300822c740cb822124062b52020c24b02560d6c0708ad529e2087c561403d85fe084c01284f7001a01a411f81c7007a011428e817b0a360aec02082d1011a02bc79781850fbe1f9424990052056418c95d804306a6077c09d80f704f2071c2be8345285a48a42d5821f07da2b0a021c04105a2009427b82230419010600697430052003404980250a360aecba1803100d2071c27b8349030a18cc2499063052a086c79787e710c220fc0e3843d07020bbc336873d0db2101201ec213004a13dc0068093007a038c01880290446010415d802509ee44fc3198219063901060148f2f0fca40ac3f187fd0fbe40140f1800d012600c40e38041063a026413c834f0419010611f8025177a007c57f403d842600fc01e8028807f003401f812f057500fe232800e807b084c0068093006200e401f803d05fd00fe01284f7001a01a480b90af0576124c0c2403d804a13dc79787e5205656ec3f187fd001a024c0188039047e078c01e82bb030a124c1fa9473063900f601284f7001a01a40249705094e40bc0b1811f052e017415340398386071c18040198032070c0df832d193a0a7a00cc213001a327400c801f86d60c7200cc23f193a009428a837f012600c42c58013003e0062018c3b305a6018a00cc0250b16004c2e0806901b22a1416081a5016a0064120401f804a17042c5840f01ae064416582cf0036017a009cc03014e010a008c16900260044261926d0fc600243fe831e802305a41b5804103124c8c01187d5068e022441181012202018c008829d0769004e24b81210311003e00680130576115c00f8ae7042600e40e084fd02d200f42bb86072bd610c445588af0c661ff49748031024a003c07d932f16d21b941a6836b0662213a01ec2bb003e00e457382bb04264d84249803d2bc900e62cc8ae70065007e00082bb003e00e401484fd2af6083201cc0390001007e2cc8065053e4fc43f2902b00721664153922709ee00940294013803e000415d8013004607fc9ad806b042600fc5738346807f01ac27e81c127e21f9481595bb050600e626b838680270aec27e802300d6004c10982c326d60d1cabd8282802701ac27e803f038205a49b080390aee181c9138431115e22d431987d70ffa1fa40188125277600241b3834701020a5412482030115000615d8001001a004c00fc0230549004e13c84fd01f2476400f82130026414401180398926020a00fc4fd04f2166400f80230d5a028c1a3401384265794828400184f20c742cc800104260aec00f8675002613dc01c80a3807e15f49f888eb28561f8c10f83ce807316640008213001a1ab401440018afa166400f82bb007200040da92550c661ff44579132807b0034a18820c80030aec03e8599000100e615d807d0b3213f40198038800300cc000402b805613b40d9400b86d606fc01e82d3053a05a403d8125049a1ffc00587d9010101ee0b4882710521ffc3ed91010012093a00bc11100a50006000801680d7000473440258046004e006806900fe009400981e303be0d4c1a68085011a0b5c082804502f605041b3807d05fe069c21e95010fce1f9441f8861223a100c2048725041a0f3421e82d703be060c0f18111034e181c258822f03ca07d40f795d707aa12cc42c80e110120bbc0b883b10669004e006842d004a004c03f811103b2162c03593990142081a01dc29f03a60caa009c025002601ec0428025002600ec03f81d90b164e64056407b83a609e201dc2a503a6098a009c35f00fe02141a680250306076401d807b034e004c3ef809da7e200a201dc00d05a60b5c0478027020d004e046807b004a02740d3803b27e21f9c3f2883f223a083443c900500fe0034012818303b201141a68085087a069c03493172b5a004c987960b01ee00241e680eb02c618040a09171052a544c83194e70ada124cb5481b0813b10b4006408d80fe00a2012c07f0052023411f8085069a0b5c03d803b004a5bc405b87e310e21ff43f388611052005404e82ff01460dac13a830d09fa442c0938b210c6e18d407d80e72a262d5c5aa873f0dfa585498f40a3804a0c7204ec00d00f602141a682d700760094b7880b70fca4474216809d054a0a9c0518759015b1a7414c40a3ad9e172c0a986012c16099a04ec085004a003403d834d05ae00ec04996f1016e1f9c430808d047e0dac04e843d0676114458e92af0cd502761a6800d01261cf43ac80a708110236006807b010a0d3416b80252de20234152808b05c6025458284fd05fd02568e282e3031a0354527408d810a0d3416b807b0076009400696f1016e1f9481587e30ffa1f7c802807f011a024404a82ff09fa57ac04c8b05021e0d3c1304095885a043c9ae82610b1617243ac869d01750236006807b010a0d3416b80252de24714171831d160a293c27e80d5031a0bfa012c06b057601fc0148c5104f201f404682ff069a021416b803b001a024c1fc80b702f604fc976802501ee1f7c802843d022250b40f382d700760d9ca8883cd22e20b3ca89831722822b1459c8713167d0236006807f18a24bb407b842d011a0bdc1958095200a205c1a6957d03d601fc134833b064d0256abe9316811b003462892ed01ee10b4035803b011a529419d80a104710236006842d0419021600680930435020ea18828280ff2b9c006407b80d6))) (q (ReplayFast.packedGroup 6 0x23c009920703ae02aa00ac01900fa0444018801b002a009415d9269006602aa012c01b0062009400c4015803600c400c8111002a0aec872849324ce00c402b40158b32006401780a908b2125c00a92690046022c26280470fbe1f8c43c87d710e229649fa932323b64b7c31281670dc60122023c047003101269858581012d00c60118019003600c4023c40d069900c600d88ed0576005400c8497008e1664028802f015e11f408887e70fbe1f8c43088790fae21c413b932323b64b7c14a816309ee18cc371836325ee51ac1a680312afa0d9c21e82d710c61024a8893f529661c943128096808f23b400c807d02220aec01982fe804b01848f6805709264a2a006c0250019004e009800c808b014c006403380660032021c0710019010602a800c807f04f40064003800603f201dc35b001900e6001824a806f037c00640358006449a018d1a3001900ae211800c8043000c07a401b8006086a00bc00305710046269800c801301d4006400380460d7c33a8009002200342508c0b000605fc29a955d09a6005c13583d10cd5004633a878700360024006800302b900260068675006e1e1c00481ab0022006c15d841328fe1f7c802963f2b5900460068675004200d401b80090056040404982130f0e4974b7c801102aa00c420988630ec21834b1988b90fc203fc1a64031801a1e1c01b80af0006135c6d940218042003200dc00d09ae006cb0e800d00460a1a00dc00d006e0aec0118093042606c408086b3054a468c01c4011801a022c08081e08013003402c8003806200a4011800d0006024c109802f003600c41a682bb2de200ecb31805b01624b74359801102d249b43f1863303c200243eb87fd05d259c47ca403b87460032001c00d007e00ec07780028077003400d803b040a028201fc00d00360aec088809300660bfa01dc1110036562415d800d012600ccb538034806f00c4014401b801a066c006803b0b1610bc001802b060e1e1c216862d21ee0b7c209801b07ba485401b82fd0a1a11d42a480ce80770034011819b0071000e0068003007609f2015c02b001900ee08081548007003401f858b0646060c049821300064a8c9cc924f18060d3416882e909ee144c31981a705760d240a9803b011e134c008403f801a008417f4039804200d6006827f020205ca015c02b02020c62016c86b001900962cc81a7075a1fec0324017ab9a18fc81b83690cb61b0c84f8393028a0842009c59900022b9c00b400f89ae0032003c34d001a0004009807d002d000e000804b00060034088834d002601f417293c300a60c2a001cb3100190006003801f069a003457382e5238e2dbc3538035000200940168003001d00b600684d7083a05b42074003887a004c001809104c2096c0874003887a004c14e82d30006099c15381eb005a2e445bc96bb22fe0ad2016c117049604ac5b9400386d6000c08b8b8e804b004c068822506160a2c2168c1304f657dc3fc400f8ae2560c62f4007803e001c57c800e800f2be401282a3069a004c018830b087a0d5400f800d057600b401f80390156001c03d800b05a60c9201cc00f007100fe0188025001a0d34151830b02d2104201ec00d040200b201cc0ab053a0c2a018d1c70019009600691c70345007e027800d0046007c26995cd09424d045cb83290099007e1a68013001a039410d8023001a04bc00f922f29b218cc07288ed057247b42498066803f013c92d834d00260034097801f0e22009405c803100a60a8a018d305001a0394097834d0daa0ae4074805706d601dc5c74025801a04bc072834d223e1b5415c80e9063a05a40df8abf15da46041b5915315e1007e006812f01ca0d3400f925d2a9e03a413c8493063a05a407c80870faa02248808056803f013c36b4019869a004e10980130032007c03c80310926463c15d8025001a409c0c64025803e00c4249918f0576070c01c802509ee0d24319925e806300e403c800d00620aec01e81c32426025201ec027022900e6042807905ae00a2018c079004a13dc01481c3030900aeae68156803f003404980d1004a13dc03f808f03860b5c28982bb030a10b400f85170121007e0e182bb27e21f7c802810f26ba09840778c00803300340098019003e02ac0158ae7011d00ae006809301a2009427b82d72a02088c3f1810f10e2146c9b582bb1802501a00fc019001a01a411b853303fa041a00cc00d00d2004c00c8423008e007c11b807303320c5c015820106a100ae11b8047001a01a401282e30055007e0098019008e00340348025003e0b4411b82710c8e00aa00fc00d01c600a400680930436003407181e30072004c00c8047004a13dc21e82e31606067c9bf82bb069218cc04f4019804a13dc0068093012201b422780d101560064071808f05ae088c08784d7003e444c89f401fa6d6003404980d1011e0b5c05582bb180255da00cc00d0126034421e80ab01220704227806d0032078c0478a57090600340498259224e0b441a09197014a0aec2499576803300fc0554013807a004c28b80250425004e109800d15ce004c0e181bf053d004e01e801303b2006400f801303b200340a980d301aa00348d582bb0026076401285b7012600c428283cd0082100c43087e701390106006809300dd004e006823f004a2ef40348093085a007c00984b30b6a) (q (ReplayFast.packedGroup 4 0x4008800b00120c04007800d000d002e00580188023004400c40078042076c0034011800600040578005003e00b40ed8db9000e002e0b48012800f0074003800180320014000801f00060014000800b0036008c00a82010206004400b94430e4d008e00280010052007400d80a90046002c009820d06be0aec0e593f90aee115c27e826f0fce1f7c16882e3107e4cbca2180ea803b007400d4021800600b200ac005000200a2008c0150081002e17f80038006006c00c834d000a0004010861f042e13dc28982bb249e18cc33882d10d6a0044005825f011d00863ac80038006081a007c01f0031001e0078a47000e295a00fc07d0041005e03e8016802b00ac1c74013800a0c72008c005053d00260028000800f00dc01a4005800a0aec003811100320bfc03e8032800b001c002811124224d040228172800f006c00281b1000e006403e80210022004c011809b002a014400b81530012004401d834d007210f453b4015813600440a9803e80270064a2180110319001eb4f800705fd001600d8025003e005408882bb00260014b4f8025802a00a2002c01900fa009c00c901d0fa621e43ed883f0046125c1a68007000a09fc33f94dc80270aec0098025007a006400a807d0222009e0198300804b0054b0080270696061c0214013802a) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40127 : (runProg 6 (evenMask 217) (s40127,get4 s40127 0) p40127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h56 h80 h85 h94 h102 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z763,Z4560,Z763,Z763⟩,⟨Z1519,Z6040,Z1519,Z1519⟩,⟨Z2435,(R (R Z7027 u52 52) u116 116),Z2435,Z2435⟩⟩,⟨⟨(R Z162 u8 8),Z3652,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),(R Z4796 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1786,Z6536,Z1786,Z1786⟩,⟨(R u56 Z2815 56),Z7228,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨Z1173,Z5090,Z1173,Z1173⟩,⟨(R Z2140 u44 44),Z6730,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7393 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4204,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1377 27),Z5236,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),(R Z6861 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3262,(R (R Z7737 u52 52) u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z787 16),Z4640,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),Z6100,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7063,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z190,Z3718,Z190,Z190⟩,⟨(R Z1011 u52 52),(R Z4847 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1846 108),(R Z6571 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2879 56),Z7259,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z480,(R Z3987 u8 8),Z480,Z480⟩,⟨Z1199,Z5118,Z1199,Z1199⟩,⟨Z2163,Z6755,Z2163,Z2163⟩,⟨(R u57 Z3106 57),(R Z7531 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4284,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1394,Z5401,Z1394,Z1394⟩,⟨Z2345,Z6900,Z2345,Z2345⟩,⟨(R u56 Z3282 56),Z7768,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,Z4724,Z887,Z887⟩,⟨(R u16 Z1622 16),Z6247,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u118 Z2574 118),(R Z7126 u94 94),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3762,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1070 85),Z4906,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2937 121),Z7310,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z509,(R Z4048 u8 8),Z509,Z509⟩,⟨Z1238,Z5146,Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z6797,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3174,(R (R Z7648 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z684 16),Z4380,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1426 91),Z5472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6949,Z2374,Z2374⟩,⟨(R Z3315 u120 120),(R Z7803 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,(R Z4762 u8 8),Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6388 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z7162,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u69 69),Z3829,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1127 85),Z5066,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6693 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z7356,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5175,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6837 u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3219,(R (R Z7684 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R Z722 u94 94),Z4472,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1501,Z5850,Z1501,Z1501⟩,⟨Z2408,Z6996,Z2408,Z2408⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z768,Z4580,Z768,Z768⟩,⟨Z1526,(R Z6060 u94 94),Z1526,Z1526⟩,⟨Z2443,Z7041,Z2443,Z2443⟩⟩,⟨⟨(R Z167 u8 8),Z3670,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z973 91),(R Z4802 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,Z6548,Z1812,Z1812⟩,⟨Z2821,Z7233,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z5103,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2145 108),(R Z6737 u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7504 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z640,Z4224,Z640,Z640⟩,⟨(R u91 Z1381 91),Z5261,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6872,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u56 Z3266 56),(R Z7743 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4656,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z6185,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2499 57),Z7085,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3724,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1015 u52 52),(R Z4857 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6585 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2915 57),Z7264,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z485,(R Z4000 u8 8),Z485,Z485⟩,⟨Z1206,Z5126,Z1206,Z1206⟩,⟨Z2188,Z6762,Z2188,Z2188⟩,⟨(R u57 Z3118 57),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4312,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1398 27),Z5431,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R Z6909 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3294,(R Z7774 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z898,(R Z4736 u8 8),Z898,Z898⟩,⟨Z1650,(R Z6264 u104 104),Z1650,Z1650⟩,⟨(R Z2591 u116 116),Z7135,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3784,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z4959,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1972 37),(R Z6627 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),Z7333,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4064,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1248,Z5150,Z1248,Z1248⟩,⟨(R u108 Z2254 108),Z6804,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3181,(R (R Z7656 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z688,Z4420,Z688,Z688⟩,⟨(R u91 Z1430 91),Z5508,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),Z6972,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3321,(R Z7810 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R Z4770 u8 8),Z927,Z927⟩,⟨(R Z1733 u38 38),(R (R Z6478 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u118 Z2797 118),(R (R Z7168 u52 52) u116 116),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z391,Z3839,Z391,Z391⟩,⟨(R u118 Z1134 118),Z5072,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u121 Z2093 121),Z6710,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R Z7362 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4144,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1318,Z5181,Z1318,Z1318⟩,⟨(R u108 Z2270 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3236,(R Z7695 u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z726 16),Z4496,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1505,Z5959,Z1505,Z1505⟩,⟨Z2416,(R Z7001 u104 104),Z2416,Z2416⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4596,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1559 27),(R Z6072 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u16 Z2450 16),(R Z7045 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z179,Z3692,Z179,Z179⟩,⟨(R u91 Z982 91),(R Z4815 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,(R (R Z6555 u52 52) u116 116),Z1817,Z1817⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7246 u94 94),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1184,Z5108,Z1184,Z1184⟩,⟨Z2152,Z6742,Z2152,Z2152⟩,⟨(R Z3074 u52 52),(R Z7516 u94 94),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u91 Z1385 91),Z5316,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z6877,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,(R (R Z7755 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z830,Z4672,Z830,Z830⟩,⟨(R u91 Z1598 91),(R Z6201 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2537 u117 117),Z7109,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3746,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1029,(R Z4865 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1894 101),Z6594,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2926 57),(R Z7270 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z497,(R Z4012 u8 8),Z497,Z497⟩,⟨(R u56 Z1216 56),Z5132,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2195 u44 44),(R Z6771 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),(R (R Z7557 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z676,Z4332,Z676,Z676⟩,⟨(R u27 Z1402 27),Z5443,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,Z6916,Z2358,Z2358⟩,⟨Z3302,Z7785,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,(R Z4754 u8 8),Z906,Z906⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6369 u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2616 u52 52),Z7144,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R u101 Z1996 101),(R (R Z6659 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u120 120),Z5158,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2258 108),(R Z6821 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3187,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3187,Z3187⟩⟩,⟨⟨Z702,Z4436,Z702,Z702⟩,⟨(R Z1469 u21 21),Z5607,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2389,Z6977,Z2389,Z2389⟩,⟨Z3341,(R (R Z7833 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R Z4784 u8 8),Z932,Z932⟩,⟨(R Z1737 u38 38),(R Z6496 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R Z7180 u104 104),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3858,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1154,Z5077,Z1154,Z1154⟩,⟨(R u121 Z2106 121),Z6715,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),(R Z7371 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4160,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨(R u108 Z2274 108),Z6850,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3245,(R (R (R Z7719 u52 52) u94 94) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z732 16),Z4524,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1509,(R (R Z6013 u52 52) u116 116),Z1509,Z1509⟩,⟨Z2427,(R Z7010 u104 104),Z2427,Z2427⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z780 16),Z4616,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1570 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2462 108),Z7052,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z186,Z3712,Z186,Z186⟩,⟨Z995,(R Z4828 u8 8),Z995,Z995⟩,⟨Z1825,Z6565,Z1825,Z1825⟩,⟨(R Z2858 u117 117),(R (R Z7253 u52 52) u116 116),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z472,(R Z3976 u8 8),Z472,Z472⟩,⟨(R u85 Z1189 85),Z5114,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2157 108),Z6747,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3094 108),Z7526,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z656,Z4272,Z656,Z656⟩,⟨(R u91 Z1390 91),Z5352,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,⟨Z3276,Z7761,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z866 65),Z4692,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1617,(R (R Z6217 u52 52) u116 116),Z1617,Z1617⟩,⟨(R (R Z2562 u52 52) u54 54),Z7116,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z287,Z3752,Z287,Z287⟩,⟨(R Z1038 u116 116),(R Z4886 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1958,(R Z6610 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2933 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z504,(R Z4028 u8 8),Z504,Z504⟩,⟨Z1229,Z5139,Z1229,Z1229⟩,⟨(R u108 Z2203 108),Z6777,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3150 121),Z7643,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4352,Z680,Z680⟩,⟨(R u91 Z1422 91),Z5463,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z6926,Z2365,Z2365⟩,⟨(R Z3311 u120 120),Z7790,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z911,(R Z4758 u8 8),Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6382,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2641 u116 116),(R Z7150 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3823,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1112,Z5062,Z1112,Z1112⟩,⟨(R u101 Z2000 101),(R (R Z6675 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2949 57),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5164,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6829 u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u118 Z3198 118),Z7676,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4452,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u85 Z1488 85),Z5735,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2404,(R Z6986 u94 94),Z2404,Z2404⟩,⟨Z3355,(R (R Z7844 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z4789 u8 8),Z936,Z936⟩,⟨Z1762,(R (R (R Z6517 u52 52) u94 94) u116 116),Z1762,Z1762⟩,⟨(R u56 Z2808 56),Z7205,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1168,Z5085,Z1168,Z1168⟩,⟨Z2122,Z6725,Z2122,Z2122⟩,⟨(R u121 Z2981 121),(R Z7376 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4180,Z605,Z605⟩,⟨(R Z1355 u94 94),Z5211,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2281 37),Z6855,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3257,(R (R (R Z7729 u52 52) u94 94) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨Z1514,Z6030,Z1514,Z1514⟩,⟨Z2431,(R Z7015 u104 104),Z2431,Z2431⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,Z4564,Z764,Z764⟩,⟨Z1521,Z6046,Z1521,Z1521⟩,⟨Z2437,Z7030,Z2437,Z2437⟩⟩,⟨⟨(R Z163 u8 8),Z3656,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z967 91),(R Z4799 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,(R Z6538 u104 104),Z1787,Z1787⟩,⟨(R u56 Z2816 56),Z7229,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1175 85),Z5091,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2141 u44 44),Z6731,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7394 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z618,Z4212,Z618,Z618⟩,⟨(R u91 Z1378 91),Z5245,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R Z6862 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3263,Z7739,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z4644,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1585 91),Z6114,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,(R (R Z7064 u52 52) u116 116),Z2488,Z2488⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨(R Z1012 u52 52),(R Z4849 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1848,(R Z6572 u104 104),Z1848,Z1848⟩,⟨(R u56 (R (R Z2880 u52 52) u54 54) 56),Z7260,(R u56 (R (R Z2880 u52 52) u54 54) 56),(R u56 (R (R Z2880 u52 52) u54 54) 56)⟩⟩,⟨⟨Z481,(R Z3988 u8 8),Z481,Z481⟩,⟨Z1201,Z5120,Z1201,Z1201⟩,⟨Z2168,(R Z6756 u104 104),Z2168,Z2168⟩,⟨(R u57 Z3110 57),(R (R Z7535 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4292,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1395 27),Z5402,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z6901,Z2348,Z2348⟩,⟨(R u56 Z3284 56),(R Z7770 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z890,Z4728,Z890,Z890⟩,⟨(R u16 Z1626 16),Z6257,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u118 Z2584 118),Z7128,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u85 Z1073 85),Z4908,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1969 37),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R Z7312 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z510,Z4052,Z510,Z510⟩,⟨Z1239,Z5147,Z1239,Z1239⟩,⟨(R u108 Z2251 108),(R Z6798 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3177,Z7650,Z3177,Z3177⟩⟩,⟨⟨(R u16 Z685 16),Z4384,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1427 91),Z5491,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),(R Z6951 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3316 u120 120),(R (R (R Z7804 u52 52) u104 104) u116 116),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z922,(R Z4765 u8 8),Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6394,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),(R (R Z7163 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5067,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u57 Z2067 57),(R (R Z6694 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2954 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5176,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2267 108),(R Z6840 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3231,(R Z7688 u94 94),Z3231,Z3231⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4476,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1502,Z5851,Z1502,Z1502⟩,⟨Z2411,(R (R Z6997 u52 52) u116 116),Z2411,Z2411⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z770,Z4584,Z770,Z770⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨(R u16 Z2444 16),(R Z7042 u94 94),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z172,Z3689,Z172,Z172⟩,⟨(R u91 Z977 91),(R Z4803 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z6552,Z1813,Z1813⟩,⟨Z2824,(R (R Z7234 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1180,Z5104,Z1180,Z1180⟩,⟨(R u108 Z2147 108),Z6738,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7506,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z642,Z4228,Z642,Z642⟩,⟨(R u91 Z1382 91),Z5262,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z6873,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3267,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3508,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4664,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z6187,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z7087 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1018,(R Z4861 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R (R Z6586 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),(R Z7266 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z488,(R Z4004 u8 8),Z488,Z488⟩,⟨(R u56 Z1208 56),Z5127,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2191 u44 44),Z6763,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3123 57),(R Z7544 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4320,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1399 27),Z5432,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),Z6911,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3296,(R Z7775 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,(R Z4751 u8 8),Z901,Z901⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6277 u52 52) u116 116),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2594,Z7136,Z2594,Z2594⟩⟩,⟨⟨(R Z324 u8 8),Z3786,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z4988,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1973 37),(R Z6628 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z7334,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1249 u120 120),Z5154,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2255 108),Z6805,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3182 u54 54),Z7658,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨Z1446,Z5571,Z1446,Z1446⟩,⟨(R Z2381 u102 102),Z6973,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3322,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,(R Z4771 u8 8),Z929,Z929⟩,⟨(R Z1734 u38 38),(R (R Z6479 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R Z7169 u52 52) u116 116),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3840,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u118 Z1137 118),Z5074,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u121 Z2096 121),Z6712,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4148,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1324,Z5182,Z1324,Z1324⟩,⟨(R u108 Z2271 108),Z6846,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3239,(R Z7699 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z728 16),Z4508,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1506,Z5996,Z1506,Z1506⟩,⟨Z2417,(R (R Z7005 u52 52) u116 116),Z2417,Z2417⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z774 u80 80),Z4600,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),Z6078,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2451 16),Z7048,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z183,Z3696,Z183,Z183⟩,⟨Z985,(R Z4816 u8 8),Z985,Z985⟩,⟨Z1818,(R (R Z6556 u52 52) u116 116),Z1818,Z1818⟩,⟨(R (R Z2854 u117 117) u120 120),Z7248,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨(R u85 Z1186 85),Z5109,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2154 108),Z6743,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7518 u52 52) u94 94) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z648,Z4252,Z648,Z648⟩,⟨(R u91 Z1387 91),Z5317,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u56 Z3272 56),Z7757,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z852 u21 21),Z4676,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,(R Z6202 u104 104),Z1606,Z1606⟩,⟨Z2541,(R Z7110 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3747,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1032,(R Z4867 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1895 101),Z6600,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2929 57),(R Z7271 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z498,(R Z4016 u8 8),Z498,Z498⟩,⟨(R u56 Z1219 56),Z5135,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2197 108),Z6773,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z677,Z4336,Z677,Z677⟩,⟨(R u27 Z1403 27),Z5453,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2359,(R Z6921 u94 94),Z2359,Z2359⟩,⟨Z3303,Z7786,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,(R Z4755 u8 8),Z907,Z907⟩,⟨(R Z1657 u80 80),(R Z6370 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2619 u52 52),(R Z7146 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z335,Z3792,Z335,Z335⟩,⟨Z1106,Z5059,Z1106,Z1106⟩,⟨(R u101 Z1997 101),(R (R Z6660 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2946,Z7341,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z546 91),Z4096,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1253 u120 120),Z5159,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2259 108),Z6823,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u118 Z3192 118),(R Z7665 u104 104),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z704,Z4440,Z704,Z704⟩,⟨Z1470,Z5637,Z1470,Z1470⟩,⟨Z2392,(R (R Z6978 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,(R Z4785 u8 8),Z933,Z933⟩,⟨(R Z1759 u102 102),(R Z6497 u94 94),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),Z7182,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3859,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1156,Z5078,Z1156,Z1156⟩,⟨(R u121 Z2109 121),(R Z6720 u94 94),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2978 121),(R Z7372 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,⟨Z1347,Z5193,Z1347,Z1347⟩,⟨(R u108 Z2275 108),Z6851,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3246,(R Z7721 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z733 16),Z4528,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1511,(R (R Z6014 u52 52) u116 116),Z1511,Z1511⟩,⟨Z2428,(R Z7011 u104 104),Z2428,Z2428⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z781 16),Z4620,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1571 27),(R (R Z6087 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,Z7056,Z2464,Z2464⟩⟩,⟨⟨Z187,Z3713,Z187,Z187⟩,⟨Z1000,(R Z4836 u8 8),Z1000,Z1000⟩,⟨Z1831,Z6567,Z1831,Z1831⟩,⟨(R u56 Z2867 56),Z7255,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z475,(R Z3979 u8 8),Z475,Z475⟩,⟨(R u85 Z1190 85),Z5115,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2158 108),Z6752,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3097 108),(R (R Z7527 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z660,Z4273,Z660,Z660⟩,⟨(R u91 Z1391 91),Z5366,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,(R Z6893 u104 104),Z2335,Z2335⟩,⟨(R u56 Z3278 56),Z7762,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4700,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u16 Z1618 16),(R (R Z6220 u52 52) u116 116),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7118 u94 94),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3754,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1039 u116 116),(R Z4888 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1959 37),(R Z6612 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2934 121),Z7286,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z506,(R Z4032 u8 8),Z506,Z506⟩,⟨Z1232,Z5141,Z1232,Z1232⟩,⟨(R u108 Z2205 108),Z6778,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3155 u117 117),(R Z7644 u104 104),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z681,Z4360,Z681,Z681⟩,⟨(R u91 Z1423 91),Z5464,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z6927,Z2367,Z2367⟩,⟨(R Z3312 u120 120),(R (R Z7792 u52 52) u116 116),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z913,(R Z4759 u8 8),Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6385 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2642 u116 116),(R Z7151 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3826,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1122 85),Z5063,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2009 u104 104),(R (R Z6676 u52 52) u116 116),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2950 57),(R Z7351 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5165,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R Z6830 u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u118 Z3201 118),(R (R Z7678 u52 52) u116 116),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z719 u80 80),Z4460,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1489,Z5736,Z1489,Z1489⟩,⟨Z2405,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2405,Z2405⟩,⟨Z3357,(R (R Z7845 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u27 Z941 27),(R Z4791 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1763 u102 102),(R (R (R Z6518 u52 52) u94 94) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2810 56),Z7206,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1169 u21 21),Z5086,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2134,Z6726,Z2134,Z2134⟩,⟨(R u121 Z2982 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4184,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1356 u94 94),Z5215,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2284 37),(R Z6857 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3258,(R Z7733 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z742,Z4548,Z742,Z742⟩,⟨Z1515,Z6034,Z1515,Z1515⟩,⟨Z2432,(R (R Z7023 u52 52) u116 116),Z2432,Z2432⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z765,Z4568,Z765,Z765⟩,⟨Z1524,Z6053,Z1524,Z1524⟩,⟨Z2438,(R (R Z7032 u52 52) u116 116),Z2438,Z2438⟩⟩,⟨⟨(R Z164 u8 8),Z3661,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z970 91),(R Z4800 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1788,(R Z6539 u104 104),Z1788,Z1788⟩,⟨Z2817,(R Z7230 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1176 85),Z5093,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2143 u44 44),Z6732,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7502,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4216,Z621,Z621⟩,⟨(R u91 Z1379 91),Z5258,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z6869,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3264,Z7740,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z790 16),Z4648,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1586 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z7066,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z192,Z3721,Z192,Z192⟩,⟨(R Z1013 u52 52),(R Z4852 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1853 108),Z6580,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R (R Z7261 u52 52) u116 116),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z482,(R Z3992 u8 8),Z482,Z482⟩,⟨Z1202,Z5122,Z1202,Z1202⟩,⟨Z2170,Z6759,Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z7540 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4304,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1396 27),Z5420,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),Z6905,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3291,(R Z7771 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4732,Z894,Z894⟩,⟨Z1628,(R Z6261 u104 104),Z1628,Z1628⟩,⟨(R u118 Z2585 118),(R Z7129 u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R Z321 u8 8),Z3776,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1079 85),Z4910,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1970 37),(R Z6622 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7315,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,Z4056,Z511,Z511⟩,⟨Z1241,Z5148,Z1241,Z1241⟩,⟨(R u108 Z2252 108),Z6801,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3179 u54 54),(R Z7652 u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u16 Z686 16),Z4404,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1428 91),Z5493,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),(R (R Z6955 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3317,(R Z7806 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,(R Z4766 u8 8),Z924,Z924⟩,⟨Z1712,(R Z6464 u104 104),Z1712,Z1712⟩,⟨(R u37 Z2714 37),Z7165,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z382,Z3833,Z382,Z382⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5070,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u57 Z2076 57),(R (R Z6696 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),Z7360,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4136,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5177,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),Z6842,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3233,(R Z7691 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z724,Z4480,Z724,Z724⟩,⟨Z1503,Z5852,Z1503,Z1503⟩,⟨Z2414,Z6999,Z2414,Z2414⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4588,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1554 27),Z6068,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2445 16),Z7043,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z173,Z3690,Z173,Z173⟩,⟨(R u91 Z979 91),(R Z4806 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,(R (R Z6553 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2850,(R Z7239 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z5106,Z1182,Z1182⟩,⟨Z2148,Z6739,Z2148,Z2148⟩,⟨Z3052,(R (R Z7508 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z643,Z4232,Z643,Z643⟩,⟨(R u91 Z1383 91),Z5297,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u56 Z3269 56),(R Z7746 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨(R u16 (R Z801 u8 8) 16),Z4668,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z6197,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1021,(R Z4862 u8 8),Z1021,Z1021⟩,⟨(R u37 Z1881 37),(R (R Z6587 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2924 57),(R Z7267 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z491,(R Z4008 u8 8),Z491,Z491⟩,⟨(R u56 Z1210 56),Z5129,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2193 u44 44),(R Z6768 u94 94),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3124 57),(R Z7545 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4324,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1400 27),Z5433,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R (R Z6913 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3297,Z7782,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z904,(R Z4752 u8 8),Z904,Z904⟩,⟨(R Z1654 u94 94),(R (R Z6280 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2606,(R (R Z7141 u52 52) u116 116),Z2606,Z2606⟩⟩,⟨⟨Z326,Z3787,Z326,Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5041,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1974 37),(R (R Z6657 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),(R Z7335 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4080,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1250 u120 120),Z5155,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2256 108),Z6819,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3184 u54 54),(R Z7661 u104 104),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z690,Z4428,Z690,Z690⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2382,(R Z6974 u104 104),Z2382,Z2382⟩,⟨Z3337,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z4773 u8 8),Z930,Z930⟩,⟨(R Z1735 u38 38),(R (R Z6480 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7176,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3841,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u118 Z1140 118),Z5075,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u121 Z2100 121),Z6713,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2975 121),Z7368,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,⟨Z1329,Z5190,Z1329,Z1329⟩,⟨(R u108 Z2272 108),Z6847,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3240,(R (R (R Z7701 u52 52) u94 94) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z729 16),Z4516,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1507,(R Z5997 u104 104),Z1507,Z1507⟩,⟨Z2418,Z7007,Z2418,Z2418⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z775 u80 80),Z4604,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z6080,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2455 16),(R (R Z7049 u52 52) u116 116),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z184,Z3707,Z184,Z184⟩,⟨Z989,(R Z4826 u8 8),Z989,Z989⟩,⟨Z1819,Z6562,Z1819,Z1819⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7249 u104 104),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,⟨(R u85 Z1187 85),Z5112,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2155 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7522,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z650,Z4256,Z650,Z650⟩,⟨(R u91 Z1388 91),Z5322,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u56 Z3273 56),Z7758,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z859 65),Z4684,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1609 16),(R Z6203 u104 104),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2551,Z7112,Z2551,Z2551⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3749,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1036,(R Z4876 u8 8),Z1036,Z1036⟩,⟨(R u101 Z1898 101),(R Z6606 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R (R Z7279 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z499,(R Z4020 u8 8),Z499,Z499⟩,⟨(R Z1222 u8 8),Z5136,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2198 108),Z6774,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3143 121),(R (R Z7563 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z678,Z4340,Z678,Z678⟩,⟨(R u27 Z1404 27),Z5454,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6922,Z2361,Z2361⟩,⟨Z3306,(R (R Z7787 u52 52) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R Z4756 u8 8),Z908,Z908⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6371 u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2632,(R Z7147 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z336,Z3801,Z336,Z336⟩,⟨Z1107,Z5060,Z1107,Z1107⟩,⟨(R u101 Z1998 101),Z6666,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2947 57),(R Z7343 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4100,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,Z5162,Z1254,Z1254⟩,⟨(R u108 Z2260 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u118 Z3195 118),Z7673,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z706,Z4444,Z706,Z706⟩,⟨(R Z1473 u21 21),Z5692,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,⟨Z3352,(R (R Z7838 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R Z4787 u8 8),Z934,Z934⟩,⟨(R Z1760 u102 102),(R (R Z6501 u94 94) u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2806,(R (R Z7184 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3860,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1158,Z5079,Z1158,Z1158⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,⟨(R u121 Z2979 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4168,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1353,Z5208,Z1353,Z1353⟩,⟨Z2276,(R (R Z6852 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3247,(R (R (R Z7723 u52 52) u94 94) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z734 16),Z4532,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1512,(R (R Z6016 u52 52) u116 116),Z1512,Z1512⟩,⟨Z2429,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2429,Z2429⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3475,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z783 16),Z4624,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1572 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2467 108),(R Z7057 u94 94),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z188,Z3715,Z188,Z188⟩,⟨Z1001,(R Z4838 u8 8),Z1001,Z1001⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6569 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u56 Z2868 56),Z7256,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z477,(R Z3980 u8 8),Z477,Z477⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u108 Z2159 108),(R Z6753 u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3100 u116 116),Z7529,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4276,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1392 91),Z5383,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R (R Z6897 u52 52) u116 116),Z2341,Z2341⟩,⟨(R u56 Z3279 56),(R (R Z7764 u52 52) u116 116),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4704,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u16 Z1620 16),Z6228,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2565 u52 52),(R Z7122 u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3756,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1040 u116 116),(R Z4902 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1960 37),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2935 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z507,(R Z4040 u8 8),Z507,Z507⟩,⟨Z1233,Z5142,Z1233,Z1233⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,⟨Z3158,Z7646,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z682 16),Z4364,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1424 91),Z5466,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R (R Z6928 u52 52) u116 116),Z2368,Z2368⟩,⟨Z3313,(R (R Z7793 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z914,(R Z4760 u8 8),Z914,Z914⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6386 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),(R (R Z7159 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3827,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1124 85),Z5064,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u56 Z2019 56),Z6682,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2951 57),Z7353,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5171,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),(R Z6833 u94 94),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3207 u94 94),Z7680,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4464,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u85 Z1493 85),Z5737,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,(R Z6990 u94 94),Z2406,Z2406⟩,⟨Z3359,Z7848,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u27 Z945 27),(R Z4792 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R (R (R Z6519 u52 52) u94 94) u116 116),Z1765,Z1765⟩,⟨(R u56 Z2811 56),(R Z7207 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3864,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1170 u21 21),Z5087,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2135,(R (R Z6727 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7388 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4188,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1357,Z5221,Z1357,Z1357⟩,⟨(R u37 Z2285 37),(R Z6858 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3259,Z7735,Z3259,Z3259⟩⟩,⟨⟨Z744,Z4552,Z744,Z744⟩,⟨Z1517,Z6036,Z1517,Z1517⟩,⟨Z2433,Z7025,Z2433,Z2433⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z766,Z4572,Z766,Z766⟩,⟨Z1525,Z6055,Z1525,Z1525⟩,⟨(R u16 Z2439 16),(R (R Z7033 u52 52) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R Z166 u8 8),Z3663,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),(R Z4801 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1791,(R Z6540 u104 104),Z1791,Z1791⟩,⟨Z2819,Z7232,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1177 85),Z5101,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2144 108),Z6736,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7503,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z639,Z4220,Z639,Z639⟩,⟨(R u91 Z1380 91),Z5259,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R (R Z6870 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3265,(R Z7742 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z796 16),Z4652,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1590 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2493 57),Z7067,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z193,Z3722,Z193,Z193⟩,⟨(R Z1014 u52 52),(R Z4853 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1859 108),Z6584,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R (R Z2885 u52 52) u54 54) 56),Z7263,(R u56 (R (R Z2885 u52 52) u54 54) 56),(R u56 (R (R Z2885 u52 52) u54 54) 56)⟩⟩,⟨⟨Z484,(R Z3996 u8 8),Z484,Z484⟩,⟨(R u56 Z1205 56),Z5125,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2181,(R (R Z6760 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u57 Z3116 57),(R Z7541 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u27 Z1397 27),Z5421,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R Z6906 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3293,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,(R Z4733 u8 8),Z896,Z896⟩,⟨Z1641,(R Z6262 u104 104),Z1641,Z1641⟩,⟨(R u118 Z2586 118),(R (R Z7133 u52 52) u116 116),(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R Z322 u8 8),Z3780,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4956,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z6624 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,⟨Z1244,Z5149,Z1244,Z1244⟩,⟨(R u108 Z2253 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3180 u54 54),Z7654,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u16 Z687 16),Z4416,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1429 91),Z5507,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z6958,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3319,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z925,(R Z4767 u8 8),Z925,Z925⟩,⟨Z1726,(R (R Z6477 u52 52) u116 116),Z1726,Z1726⟩,⟨(R (R Z2722 u21 21) u54 54),Z7166,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z385,Z3835,Z385,Z385⟩,⟨Z1133,Z5071,Z1133,Z1133⟩,⟨(R u57 Z2080 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2956 57),Z7361,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4140,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨(R u108 Z2269 108),Z6843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3234,(R (R (R Z7693 u52 52) u94 94) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z725 16),Z4492,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1504,Z5918,Z1504,Z1504⟩,⟨Z2415,Z7000,Z2415,Z2415⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z4592,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1558 27),(R Z6070 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,Z7044,Z2449,Z2449⟩⟩,⟨⟨Z177,Z3691,Z177,Z177⟩,⟨(R u91 Z980 91),(R Z4810 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,(R (R Z6554 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2852,(R (R (R Z7244 u52 52) u94 94) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1183,Z5107,Z1183,Z1183⟩,⟨Z2150,(R Z6740 u104 104),Z2150,Z2150⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7512 u94 94),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z645,Z4244,Z645,Z645⟩,⟨(R u91 Z1384 91),Z5314,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z6876,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,(R Z7747 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4669,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z6200,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),Z7108,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z247,Z3745,Z247,Z247⟩,⟨Z1027,(R Z4863 u8 8),Z1027,Z1027⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6588 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2925 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z492,(R Z4009 u8 8),Z492,Z492⟩,⟨(R u56 Z1214 56),Z5131,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2194 u44 44),Z6770,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),(R (R Z7553 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4328,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1401 27),Z5442,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,Z6915,Z2356,Z2356⟩,⟨Z3300,(R (R Z7783 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z905,(R Z4753 u8 8),Z905,Z905⟩,⟨(R (R Z1655 u80 80) u94 94),Z6366,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2613,Z7143,Z2613,Z2613⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5057,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1995 101),(R (R Z6658 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2944 121),Z7337,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u120 120),Z5156,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2257 108),Z6820,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u118 Z3186 118),(R Z7662 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z691,Z4432,Z691,Z691⟩,⟨Z1457,Z5601,Z1457,Z1457⟩,⟨Z2388,Z6976,Z2388,Z2388⟩,⟨Z3339,(R Z7817 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,(R Z4774 u8 8),Z931,Z931⟩,⟨Z1736,(R Z6494 u94 94),Z1736,Z1736⟩,⟨(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),Z7179,(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z402 u104 104),Z3854,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨(R u121 Z2102 121),Z6714,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),Z7369,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4156,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1330,Z5191,Z1330,Z1330⟩,⟨(R u108 Z2273 108),(R Z6848 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3241,(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z731 16),Z4520,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1508,(R Z6000 u104 104),Z1508,Z1508⟩,⟨Z2424,Z7008,Z2424,Z2424⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z778 16),Z4612,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),(R (R Z6085 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2456 u44 44),Z7051,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z185,Z3708,Z185,Z185⟩,⟨Z992,(R Z4827 u8 8),Z992,Z992⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,⟨(R (R Z2856 u117 117) u120 120),Z7251,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z471,Z3954,Z471,Z471⟩,⟨(R u85 Z1188 85),Z5113,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2156 108),Z6746,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u108 Z3090 108),(R Z7523 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z654,Z4264,Z654,Z654⟩,⟨(R u91 Z1389 91),Z5341,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,Z6883,Z2325,Z2325⟩,⟨(R u56 Z3275 56),(R (R Z7759 u52 52) u116 116),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4688,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u16 Z1614 16),(R Z6204 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2561,(R (R Z7114 u52 52) u116 116),Z2561,Z2561⟩⟩,⟨⟨(R Z272 u38 38),Z3750,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1037 u116 116),(R Z4884 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R Z6608 u104 104),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,⟨(R u121 Z2931 121),Z7281,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z501,(R Z4024 u8 8),Z501,Z501⟩,⟨Z1228,Z5137,Z1228,Z1228⟩,⟨(R u108 Z2201 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7639 u52 52) u94 94) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z679,Z4348,Z679,Z679⟩,⟨(R u91 Z1421 91),Z5457,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R Z6924 u104 104),Z2362,Z2362⟩,⟨Z3309,Z7789,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z909,(R Z4757 u8 8),Z909,Z909⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6372 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z346,Z3805,Z346,Z346⟩,⟨Z1109,Z5061,Z1109,Z1109⟩,⟨(R u101 Z1999 101),(R (R Z6673 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2948 57),(R Z7347 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4104,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5163,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),Z6827,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3196,(R (R Z7674 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4448,Z715,Z715⟩,⟨(R u85 Z1487 85),Z5732,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2403,(R Z6983 u94 94),Z2403,Z2403⟩,⟨Z3353,(R (R Z7839 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R Z4788 u8 8),Z935,Z935⟩,⟨(R Z1761 u102 102),(R Z6512 u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2807 56),(R Z7204 u94 94),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1167,Z5081,Z1167,Z1167⟩,⟨Z2117,(R Z6723 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2980 121),(R Z7375 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4172,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1354 u94 94),Z5209,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2278 37),Z6854,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3251,(R (R (R Z7728 u52 52) u94 94) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z737,Z4536,Z737,Z737⟩,⟨Z1513,Z6028,Z1513,Z1513⟩,⟨Z2430,(R Z7014 u104 104),Z2430,Z2430⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z784 16),Z4632,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),Z6094,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2473 108),(R Z7060 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z189,Z3716,Z189,Z189⟩,⟨Z1003,(R Z4839 u8 8),Z1003,Z1003⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6570 u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u56 Z2869 56),(R Z7257 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z478,(R Z3984 u8 8),Z478,Z478⟩,⟨Z1194,Z5117,Z1194,Z1194⟩,⟨Z2161,Z6754,Z2161,Z2161⟩,⟨Z3105,Z7530,Z3105,Z3105⟩⟩,⟨⟨(R Z666 u69 69),Z4280,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1393 91),Z5388,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6899,Z2342,Z2342⟩,⟨(R u56 Z3281 56),(R (R Z7765 u52 52) u116 116),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨Z1621,Z6237,Z1621,Z1621⟩,⟨(R u118 Z2573 118),(R (R (R Z7124 u52 52) u94 94) u116 116),(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3757,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1041 u116 116),Z4905,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1961 37),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2936 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z508,(R Z4044 u8 8),Z508,Z508⟩,⟨Z1235,Z5145,Z1235,Z1235⟩,⟨Z2222,Z6796,Z2222,Z2222⟩,⟨Z3168,Z7647,Z3168,Z3168⟩⟩,⟨⟨(R u16 Z683 16),Z4372,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1425 91),Z5468,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,(R Z6948 u94 94),Z2371,Z2371⟩,⟨(R Z3314 u120 120),Z7796,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z918,(R Z4761 u8 8),Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6387 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u116 116),Z7161,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3828,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5065,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u56 Z2028 56),Z6684,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2952 57),(R Z7354 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5172,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3211,(R (R Z7683 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4468,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z5751,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2407,(R Z6993 u104 104),Z2407,Z2407⟩,⟨Z3372,(R (R Z7851 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,⟨(R u27 Z954 27),(R Z4793 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,(R (R (R Z6520 u52 52) u94 94) u116 116),Z1773,Z1773⟩,⟨(R u56 Z2813 56),(R (R Z7211 u52 52) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1172 u21 21),Z5089,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2138 u44 44),Z6729,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7391,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4196,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1358 u94 94),Z5235,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2287 37),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3260,Z7736,Z3260,Z3260⟩⟩,⟨⟨Z761,Z4556,Z761,Z761⟩,⟨Z1518,Z6038,Z1518,Z1518⟩,⟨Z2434,Z7026,Z2434,Z2434⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40127 ok40127)
